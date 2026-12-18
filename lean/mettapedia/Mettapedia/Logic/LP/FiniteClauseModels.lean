module

public import Mettapedia.Logic.LP.FirstOrderBridge
public import Mettapedia.Logic.LP.PropositionalConnectionCore
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.EquivFin
meta import Mettapedia.Logic.LP.FirstOrderBridge
meta import Mettapedia.Logic.LP.PropositionalConnectionCore
meta import Mathlib.Data.Fintype.Pi
meta import Mathlib.Data.Fintype.EquivFin

/-!
# Finite interpretations of universal clauses with equality

A model candidate gives total tables at the declaration arities. Checking
requires every assignment, including the empty assignment to a ground
clause. On function-free signatures a model can be restricted to the
values of constants (or a singleton if there are none). The distinction
between a domain size and an enumeration budget matters: searching less
than the bound need not decide anything.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.ClauseModels

open FirstOrderBridge

abbrev Test (σ : LPSignature) := Atom σ ⊕ Term σ × Term σ
abbrev Problem (σ : LPSignature) := ConnCNF (Test σ)

variable {σ : LPSignature} {D : Type*}

def Holds [(language σ).Structure D] (ρ : σ.vars → D) : Test σ → Prop
  | .inl p => realizeAtom ρ p
  | .inr (s,t) => realizeTerm ρ s = realizeTerm ρ t

def TrueAt [(language σ).Structure D] (ρ : σ.vars → D) : Lit (Test σ) → Prop
  | .pos p => Holds ρ p
  | .neg p => ¬ Holds ρ p

def Models (cs : Problem σ) (D : Type*) [(language σ).Structure D] : Prop :=
  ∀ c ∈ cs, ∀ ρ : σ.vars → D, ∃ l ∈ c, TrueAt ρ l

structure Tables (σ : LPSignature) (n : ℕ) where
  constant : σ.constants → Fin n
  func : (f : σ.functionSymbols) → (Fin (σ.functionArity f) → Fin n) → Fin n
  pred : (r : σ.relationSymbols) → (Fin (σ.relationArity r) → Fin n) → Bool

variable {n : ℕ} (T : Tables σ n)

@[instance_reducible] def Tables.structureOf : (language σ).Structure (Fin n) where
  funMap
    | .constant c, _ => T.constant c
    | .function f, vs => T.func f vs
  RelMap
    | .relation r, vs => T.pred r vs = true

def lookup (ρ : σ.vars → Fin n) : Term σ → Fin n
  | .var x => ρ x
  | .const c => T.constant c
  | .app f ts => T.func f (fun i => lookup ρ (ts i))

def evaluate (ρ : σ.vars → Fin n) : Test σ → Bool
  | .inl p => T.pred p.symbol (fun i => lookup T ρ (p.args i))
  | .inr (s,t) => lookup T ρ s == lookup T ρ t

def accepts (ρ : σ.vars → Fin n) : Lit (Test σ) → Bool
  | .pos p => evaluate T ρ p
  | .neg p => !evaluate T ρ p

theorem lookup_realize (ρ : σ.vars → Fin n) (t : Term σ) :
    lookup T ρ t = @realizeTerm σ (Fin n) T.structureOf ρ t := by
  induction t with
  | var | const => rfl
  | app f ts ih =>
    rw [lookup]
    exact congrArg (T.func f) (funext ih)

theorem evaluate_iff (ρ : σ.vars → Fin n) (t : Test σ) :
    evaluate T ρ t = true ↔ @Holds σ (Fin n) T.structureOf ρ t := by
  let _ : (language σ).Structure (Fin n) := T.structureOf
  rcases t with p | ⟨s,t⟩
  · rw [evaluate, Holds, realizeAtom]
    simp only [lookup_realize]
    rfl
  · simp [evaluate, lookup_realize, Holds]

theorem accepts_iff (ρ : σ.vars → Fin n) (l : Lit (Test σ)) :
    accepts T ρ l = true ↔ @TrueAt σ (Fin n) T.structureOf ρ l := by
  cases l <;> simp [accepts, TrueAt, ← evaluate_iff]

section Checking

variable [Fintype σ.vars] [DecidableEq σ.vars]

def check (cs : Problem σ) : Bool :=
  n != 0 && cs.all fun c => decide (∀ ρ : σ.vars → Fin n, c.any (accepts T ρ) = true)

theorem check_iff (cs : Problem σ) :
    check T cs = true ↔ 0 < n ∧ @Models σ cs (Fin n) T.structureOf := by
  simp [check, Models, List.all_eq_true, List.any_eq_true, accepts_iff, Nat.pos_iff_ne_zero]

end Checking

section Restriction

variable [S : (language σ).Structure D] {cs : Problem σ}
  (ff : σ.isFunctionFree)
include ff

/-- Only the image of the constants is needed. A substructure uses
literal equality, so distinct but co-denoting constant names must not
be forced to name different elements. -/
theorem restrict_to (m : Models cs D) (e : Fin n → D) (inj : Function.Injective e)
    (cover : ∀ c : σ.constants, ∃ i, e i =
      S.funMap (.constant c) Fin.elim0) :
    ∃ U : Tables σ n, @Models σ cs (Fin n) U.structureOf := by
  classical
  choose constants represent using cover
  let U : Tables σ n := {
    constant := constants
    func := fun f => (ff.false f).elim
    pred := fun r args => decide (S.RelMap (.relation r) (e ∘ args)) }
  refine ⟨U, ?_⟩
  let _ := U.structureOf
  intro clause hc ρ
  have term (t : Term σ) :
      e (realizeTerm ρ t) = realizeTerm (e ∘ ρ) t := by
    cases t with
    | var => rfl
    | const c => exact represent c
    | app f _ => exact (ff.false f).elim
  have test (p : Test σ) : Holds ρ p ↔ Holds (e ∘ ρ) p := by
    rcases p with p | ⟨s,t⟩
    · change decide (S.RelMap (.relation p.symbol)
        (e ∘ fun i => realizeTerm ρ (p.args i))) = true ↔ _
      simp only [decide_eq_true_eq, Function.comp_def, term]
      rfl
    · simp only [Holds, ← term, inj.eq_iff]
  obtain ⟨l,hl,truth⟩ := m clause hc (e ∘ ρ)
  refine ⟨l,hl,?_⟩
  cases l <;> simpa only [TrueAt, test] using truth

end Restriction

def bound (σ : LPSignature) [Fintype σ.constants] := max 1 (Fintype.card σ.constants)

theorem small_model [S : (language σ).Structure D] [Nonempty D] [Fintype σ.constants]
    {cs : Problem σ} (ff : σ.isFunctionFree) (m : Models cs D) :
    ∃ k, 0 < k ∧ k ≤ bound σ ∧ ∃ U : Tables σ k, @Models σ cs (Fin k) U.structureOf := by
  classical
  by_cases inhabited : Nonempty σ.constants
  · let f : σ.constants → D := fun c => S.funMap (.constant c) Fin.elim0
    let range := Set.range f
    let _ : Fintype range := Fintype.ofSurjective (Set.rangeFactorization f)
      (by rintro ⟨x,c,rfl⟩; exact ⟨c,rfl⟩)
    let iso := Fintype.equivFin range
    let e : Fin (Fintype.card range) → D := fun i => (iso.symm i).val
    have nonempty : Nonempty range := ⟨Set.rangeFactorization f (Classical.choice inhabited)⟩
    refine ⟨_, Fintype.card_pos, le_trans (Fintype.card_range_le f) (le_max_right ..),
      restrict_to ff m e ?_ ?_⟩
    · exact fun _ _ h => iso.symm.injective (Subtype.ext h)
    · intro c
      refine ⟨iso (Set.rangeFactorization f c),?_⟩
      simp only [e, Equiv.symm_apply_apply]
      rfl
  · let x : D := Classical.choice inferInstance
    exact ⟨1, Nat.zero_lt_one, le_max_left ..,
      restrict_to ff m (fun _ => x) (fun i j _ => Subsingleton.elim i j)
        (fun c => (inhabited ⟨c⟩).elim)⟩

def tablesEquiv (σ : LPSignature) (k : ℕ) :
    ((σ.constants → Fin k) ×
      ((f : σ.functionSymbols) → (Fin (σ.functionArity f) → Fin k) → Fin k) ×
      ((p : σ.relationSymbols) → (Fin (σ.relationArity p) → Fin k) → Bool)) ≃
        Tables σ k where
  toFun t := ⟨t.1,t.2.1,t.2.2⟩
  invFun t := (t.constant,t.func,t.pred)
  left_inv _ := rfl
  right_inv _ := rfl

section Finite

variable [Fintype σ.constants] [DecidableEq σ.constants] [Fintype σ.functionSymbols]
  [DecidableEq σ.functionSymbols] [Fintype σ.relationSymbols] [DecidableEq σ.relationSymbols]
  [Fintype σ.vars] [DecidableEq σ.vars]

instance (k : ℕ) : Fintype (Tables σ k) := Fintype.ofEquiv _ (tablesEquiv σ k)

/-- All nonempty domain sizes through the given limit. A true result
is sound even for signatures with function symbols. -/
def search (cs : Problem σ) (limit : ℕ) : Bool :=
  decide (∃ j : Fin limit, ∃ U : Tables σ (j.val+1), check U cs = true)

theorem search_iff (cs : Problem σ) (limit : ℕ) :
    search cs limit = true ↔ ∃ k, 0 < k ∧ k ≤ limit ∧
        ∃ U : Tables σ k, @Models σ cs (Fin k) U.structureOf := by
  rw [search, decide_eq_true_eq]
  constructor
  · rintro ⟨j,U,h⟩
    exact ⟨_, Nat.succ_pos _, j.isLt, U, ((check_iff U cs).mp h).2⟩
  · rintro ⟨_ | n, pos, le, U, ok⟩
    · contradiction
    exact ⟨⟨n,le⟩, U, (check_iff U cs).mpr ⟨pos,ok⟩⟩

/-- Only under the structural hypothesis and a sufficient bound
does a completed negative search rule out *arbitrary* models. -/
theorem excludes [S : (language σ).Structure D] [Nonempty D]
    {cs : Problem σ} {limit : ℕ}
    (ff : σ.isFunctionFree) (enough : bound σ ≤ limit)
    (miss : search cs limit = false) : ¬ Models cs D := by
  intro m
  obtain ⟨k,pos,le,witness⟩ := small_model ff m
  have yes := (search_iff cs limit).mpr ⟨k,pos,le.trans enough,witness⟩
  simp [yes] at miss

end Finite

namespace Controls

abbrev two : LPSignature where
  constants := Bool
  vars := Bool
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Empty
  functionArity := Empty.elim

def apart : Problem two := [[.neg (.inr (.const false,.const true))]]
def alone : Problem two := [[.pos (.inr (.var false,.var true))]]
def clash : Problem two := apart ++ alone

theorem reached_bound : bound two = 2 := by decide
theorem no_function_symbols : two.isFunctionFree := inferInstanceAs (IsEmpty Empty)

#guard !search apart 1
#guard search apart 2
#guard search alone 1
#guard !search clash 2

end Controls

end Mettapedia.Logic.LP.ClauseModels
