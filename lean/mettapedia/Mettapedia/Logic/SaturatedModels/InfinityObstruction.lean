module

public import Mettapedia.Logic.LP.FiniteClauseModels
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Tactic.FinCases

/-!
# Definable Infinity Obstructions (Proving No Finite Model Exists)

Discovering an infinite model of a clause set `Φ` certifies satisfiability (`∃ M, Infinite M ∧
Models Φ M`), *not* that `Φ` has no finite model. Conversely, proving that *no finite model
exists* (`∀ M [Finite M], ¬ Models Φ M`) requires an explicit obstruction derived from `Φ`.

This module formalizes three general, reusable obstruction principles and instantiates them
on concrete first-order and unit-equational theories:
1. `no_finite_model_of_inj_miss`: any definable injective unary operation omitting a point
   precludes finite models (instantiated on the bicyclic monoid `{m(e,x)=x, m(x,e)=x, assoc,
   m(p,q)=e, m(q,p)≠e}`).
2. `no_finite_model_of_cantor_pairing`: any definable pairing operation with left inverses
   `fst`, `snd` and two distinct constants precludes finite models, since `|M|² ≤ |M|` forces
   `|M| ≤ 1` (instantiated on Cantor pairing `{fst(pair(x,y))=x, snd(pair(x,y))=y, a≠b}`).
3. `no_finite_model_of_strict_serial_order`: any definable irreflexive, transitive, serial
   relation precludes nonempty finite models via pigeonhole on an iterated chain (instantiated
   on `{¬lt(x,x), ¬lt(x,y) ∨ ¬lt(y,z) ∨ lt(x,z), lt(x,s(x))}`).
4. Negative control (`semigroup_has_finite_model`): the non-commutative semigroup
   `{f(f(x,y),z)=f(x,f(y,z)), f(a,b)≠f(b,a)}` has an infinite convergent TRS quotient *and*
   a 2-element finite model, formally separating the two judgments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.Obstruction

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderBridge
open Mettapedia.Logic.LP.ClauseModels

universe u v w

/-! ## General finite-carrier impossibility theorems -/

/-- Obstruction 1: a definable injective self-map omitting a point rules out all finite models. -/
theorem no_finite_model_of_inj_miss {σ : LPSignature.{u, u, v, u}} {cs : Problem σ}
    {M : Type w} [Finite M] [(language σ).Structure M]
    (witness : Models cs M →
      ∃ (f : M → M) (c : M), Function.Injective f ∧ ∀ x, f x ≠ c) :
    ¬ Models cs M := by
  intro hm
  obtain ⟨f, c, hinj, hmiss⟩ := witness hm
  obtain ⟨x, hx⟩ := Finite.surjective_of_injective hinj c
  exact hmiss x hx

/-- Obstruction 2: a definable Cantor pairing (`fst (pair x y) = x`, `snd (pair x y) = y`)
    together with two distinct elements rules out all finite models (`|M|² ≤ |M|` forces `|M| ≤ 1`). -/
theorem no_finite_model_of_cantor_pairing {σ : LPSignature.{u, u, v, u}} {cs : Problem σ}
    {M : Type w} [Finite M] [(language σ).Structure M]
    (witness : Models cs M →
      ∃ (pair : M × M → M) (fst snd : M → M) (a b : M),
        (∀ x y, fst (pair (x, y)) = x) ∧
        (∀ x y, snd (pair (x, y)) = y) ∧
        a ≠ b) :
    ¬ Models cs M := by
  classical
  intro hm
  obtain ⟨pair, fst, snd, a, b, hfst, hsnd, hne⟩ := witness hm
  have hinj : Function.Injective pair := by
    intro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq
    have hx : x₁ = x₂ := by
      calc x₁ = fst (pair (x₁, y₁)) := (hfst x₁ y₁).symm
           _  = fst (pair (x₂, y₂)) := congrArg fst heq
           _  = x₂ := hfst x₂ y₂
    have hy : y₁ = y₂ := by
      calc y₁ = snd (pair (x₁, y₁)) := (hsnd x₁ y₁).symm
           _  = snd (pair (x₂, y₂)) := congrArg snd heq
           _  = y₂ := hsnd x₂ y₂
    exact Prod.ext hx hy
  have _ : Fintype M := Fintype.ofFinite M
  have hle : Fintype.card (M × M) ≤ Fintype.card M := Fintype.card_le_of_injective pair hinj
  rw [Fintype.card_prod] at hle
  have htwo : 1 < Fintype.card M := Fintype.one_lt_card_iff.mpr ⟨a, b, hne⟩
  have hmul : 2 * Fintype.card M ≤ Fintype.card M * Fintype.card M :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Obstruction 3: a definable irreflexive, transitive, serial relation rules out all nonempty
    finite models. -/
theorem no_finite_model_of_strict_serial_order {σ : LPSignature.{u, u, v, u}} {cs : Problem σ}
    {M : Type w} [Finite M] [Nonempty M] [(language σ).Structure M]
    (witness : Models cs M →
      ∃ (R : M → M → Prop),
        (∀ x, ¬ R x x) ∧
        (∀ x y z, R x y → R y z → R x z) ∧
        (∀ x, ∃ y, R x y)) :
    ¬ Models cs M := by
  classical
  intro hm
  obtain ⟨R, hirrefl, htrans, hserial⟩ := witness hm
  choose next hnext using hserial
  obtain ⟨x₀⟩ := ‹Nonempty M›
  let seq : ℕ → M := fun k => next^[k] x₀
  have hchain : ∀ i d, R (seq i) (seq (i + d + 1)) := by
    intro i d
    induction d with
    | zero =>
        simpa [seq, Function.iterate_succ_apply'] using hnext (seq i)
    | succ d ih =>
        have hstep : R (seq (i + d + 1)) (seq (i + (d + 1) + 1)) := by
          have : i + (d + 1) + 1 = (i + d + 1) + 1 := by omega
          rw [this]
          simpa [seq, Function.iterate_succ_apply'] using hnext (seq (i + d + 1))
        exact htrans _ _ _ ih hstep
  have hlt : ∀ i j, i < j → R (seq i) (seq j) := by
    intro i j hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
    simpa [Nat.add_assoc, Nat.add_comm] using hchain i d
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with h | h
  · have hr := hlt i j h
    rw [heq] at hr
    exact hirrefl _ hr
  · have hr := hlt j i h
    rw [heq] at hr
    exact hirrefl _ hr

/-! ## Concrete instantiations -/

namespace BicyclicMonoid

inductive Const where | e | p | q deriving DecidableEq
inductive Var where | x | y | z deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Var
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity := fun _ => 2

def mul (s t : Term sig) : Term sig := .app () ![s, t]

def cLid : List (Lit (Test sig)) := [.pos (.inr (mul (.const .e) (.var .x), .var .x))]
def cRid : List (Lit (Test sig)) := [.pos (.inr (mul (.var .x) (.const .e), .var .x))]
def cAssoc : List (Lit (Test sig)) :=
  [.pos (.inr (mul (mul (.var .x) (.var .y)) (.var .z),
               mul (.var .x) (mul (.var .y) (.var .z))))]
def cPQ : List (Lit (Test sig)) := [.pos (.inr (mul (.const .p) (.const .q), .const .e))]
def cNotQP : List (Lit (Test sig)) := [.neg (.inr (mul (.const .q) (.const .p), .const .e))]

def clauses : Problem sig := [cLid, cRid, cAssoc, cPQ, cNotQP]

private theorem realize_mul {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s t : Term sig) :
    realizeTerm ρ (mul s t) = S.funMap (.function ()) ![realizeTerm ρ s, realizeTerm ρ t] := by
  simp only [mul, realizeTerm]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The bicyclic monoid unit-equational theory admits no finite model. -/
theorem no_finite_model (M : Type w) [Finite M] [S : (language sig).Structure M] :
    ¬ Models clauses M := by
  refine no_finite_model_of_inj_miss fun hm => ?_
  let m : M → M → M := fun a b => S.funMap (.function ()) ![a, b]
  let e : M := S.funMap (.constant .e) Fin.elim0
  let p : M := S.funMap (.constant .p) Fin.elim0
  let q : M := S.funMap (.constant .q) Fin.elim0
  have hlid : ∀ a : M, m e a = a := fun a => by
    obtain ⟨l, hl, htrue⟩ := hm cLid (by simp [clauses]) (fun _ => a)
    simp only [cLid, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_mul, realizeTerm, m, e] using htrue
  have hrid : ∀ a : M, m a e = a := fun a => by
    obtain ⟨l, hl, htrue⟩ := hm cRid (by simp [clauses]) (fun _ => a)
    simp only [cRid, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_mul, realizeTerm, m, e] using htrue
  have hassoc : ∀ a b c : M, m (m a b) c = m a (m b c) := fun a b c => by
    let ρ : Var → M := fun | .x => a | .y => b | .z => c
    obtain ⟨l, hl, htrue⟩ := hm cAssoc (by simp [clauses]) ρ
    simp only [cAssoc, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_mul, realizeTerm, m, ρ] using htrue
  have hpq : m p q = e := by
    obtain ⟨l, hl, htrue⟩ := hm cPQ (by simp [clauses]) (fun _ => e)
    simp only [cPQ, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_mul, realizeTerm, m, p, q, e] using htrue
  have hqp : m q p ≠ e := by
    obtain ⟨l, hl, htrue⟩ := hm cNotQP (by simp [clauses]) (fun _ => e)
    simp only [cNotQP, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_mul, realizeTerm, m, p, q, e] using htrue
  refine ⟨fun a => m q a, e, ?_, ?_⟩
  · intro a b hab
    dsimp only at hab
    calc a = m e a := (hlid a).symm
         _ = m (m p q) a := by rw [hpq]
         _ = m p (m q a) := hassoc p q a
         _ = m p (m q b) := by rw [hab]
         _ = m (m p q) b := (hassoc p q b).symm
         _ = m e b := by rw [hpq]
         _ = b := hlid b
  · intro a ha
    dsimp only at ha
    have hap : p = a := by
      calc p = m p e := (hrid p).symm
           _ = m p (m q a) := by rw [ha]
           _ = m (m p q) a := (hassoc p q a).symm
           _ = m e a := by rw [hpq]
           _ = a := hlid a
    exact hqp (by rw [hap, ha])

end BicyclicMonoid

namespace CantorPairing

inductive Const where | a | b deriving DecidableEq
inductive Func where | pair | fst | snd deriving DecidableEq
inductive Var where | x | y deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Var
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Func
  functionArity := fun | .pair => 2 | .fst => 1 | .snd => 1

def pairT (s t : Term sig) : Term sig := .app Func.pair ![s, t]
def fstT (s : Term sig) : Term sig := .app Func.fst ![s]
def sndT (s : Term sig) : Term sig := .app Func.snd ![s]

def cFst : List (Lit (Test sig)) := [.pos (.inr (fstT (pairT (.var .x) (.var .y)), .var .x))]
def cSnd : List (Lit (Test sig)) := [.pos (.inr (sndT (pairT (.var .x) (.var .y)), .var .y))]
def cAB : List (Lit (Test sig)) := [.neg (.inr (.const .a, .const .b))]

def clauses : Problem sig := [cFst, cSnd, cAB]

private theorem realize_pair {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s t : Term sig) :
    realizeTerm ρ (pairT s t) = S.funMap (.function Func.pair) ![realizeTerm ρ s, realizeTerm ρ t] := by
  simp only [pairT, realizeTerm]
  congr 1; funext i; fin_cases i <;> rfl

private theorem realize_fst {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s : Term sig) :
    realizeTerm ρ (fstT s) = S.funMap (.function Func.fst) ![realizeTerm ρ s] := by
  simp only [fstT, realizeTerm]
  congr 1; funext i; fin_cases i; rfl

private theorem realize_snd {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s : Term sig) :
    realizeTerm ρ (sndT s) = S.funMap (.function Func.snd) ![realizeTerm ρ s] := by
  simp only [sndT, realizeTerm]
  congr 1; funext i; fin_cases i; rfl

/-- Cantor pairing with two distinct constants admits no finite model. -/
theorem no_finite_model (M : Type w) [Finite M] [S : (language sig).Structure M] :
    ¬ Models clauses M := by
  refine no_finite_model_of_cantor_pairing fun hm => ?_
  let pairF : M × M → M := fun ⟨x, y⟩ => S.funMap (FunctionSymbol.function (σ := sig) Func.pair) ![x, y]
  let fstF : M → M := fun x => S.funMap (FunctionSymbol.function (σ := sig) Func.fst) ![x]
  let sndF : M → M := fun x => S.funMap (FunctionSymbol.function (σ := sig) Func.snd) ![x]
  let aM : M := S.funMap (.constant .a) Fin.elim0
  let bM : M := S.funMap (.constant .b) Fin.elim0
  refine ⟨pairF, fstF, sndF, aM, bM, ?_, ?_, ?_⟩
  · intro x y
    let ρ : Var → M := fun | .x => x | .y => y
    obtain ⟨l, hl, htrue⟩ := hm cFst (by simp [clauses]) ρ
    simp only [cFst, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_fst, realize_pair, realizeTerm, pairF, fstF, ρ] using htrue
  · intro x y
    let ρ : Var → M := fun | .x => x | .y => y
    obtain ⟨l, hl, htrue⟩ := hm cSnd (by simp [clauses]) ρ
    simp only [cSnd, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_snd, realize_pair, realizeTerm, pairF, sndF, ρ] using htrue
  · obtain ⟨l, hl, htrue⟩ := hm cAB (by simp [clauses]) (fun _ => aM)
    simp only [cAB, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realizeTerm, aM, bM] using htrue

end CantorPairing

namespace StrictSerialOrder

inductive Var where | x | y | z deriving DecidableEq

abbrev sig : LPSignature where
  constants := Unit
  vars := Var
  relationSymbols := Unit
  relationArity := fun _ => 2
  functionSymbols := Unit
  functionArity := fun _ => 1

def succT (t : Term sig) : Term sig := .app () ![t]
def ltA (s t : Term sig) : Atom sig := ⟨(), ![s, t]⟩

def cIrrefl : List (Lit (Test sig)) := [.neg (.inl (ltA (.var .x) (.var .x)))]
def cTrans : List (Lit (Test sig)) :=
  [.neg (.inl (ltA (.var .x) (.var .y))),
   .neg (.inl (ltA (.var .y) (.var .z))),
   .pos (.inl (ltA (.var .x) (.var .z)))]
def cSerial : List (Lit (Test sig)) := [.pos (.inl (ltA (.var .x) (succT (.var .x))))]

def clauses : Problem sig := [cIrrefl, cTrans, cSerial]

private theorem realize_succ {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s : Term sig) :
    realizeTerm ρ (succT s) = S.funMap (.function ()) ![realizeTerm ρ s] := by
  simp only [succT, realizeTerm]
  congr 1; funext i; fin_cases i; rfl

private theorem realize_lt {M : Type w} [S : (language sig).Structure M]
    (ρ : Var → M) (s t : Term sig) :
    realizeAtom ρ (ltA s t) ↔ S.RelMap (.relation ()) ![realizeTerm ρ s, realizeTerm ρ t] := by
  simp only [ltA, realizeAtom]
  have h : (fun i : Fin 2 => realizeTerm ρ (![s, t] i)) = ![realizeTerm ρ s, realizeTerm ρ t] := by
    funext i; fin_cases i <;> rfl
  rw [h]

/-- Strict irreflexive transitive serial order admits no nonempty finite model. -/
theorem no_finite_model (M : Type w) [Finite M] [Nonempty M] [S : (language sig).Structure M] :
    ¬ Models clauses M := by
  refine no_finite_model_of_strict_serial_order fun hm => ?_
  let R : M → M → Prop := fun a b => S.RelMap (.relation ()) ![a, b]
  let succF : M → M := fun a => S.funMap (.function ()) ![a]
  refine ⟨R, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨l, hl, htrue⟩ := hm cIrrefl (by simp [clauses]) (fun _ => a)
    simp only [cIrrefl, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_lt, realizeTerm, R] using htrue
  · intro a b c hab hbc
    let ρ : Var → M := fun | .x => a | .y => b | .z => c
    obtain ⟨l, hl, htrue⟩ := hm cTrans (by simp [clauses]) ρ
    simp only [cTrans, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl
    · exact absurd hab (by simpa [TrueAt, Holds, realize_lt, realizeTerm, R, ρ] using htrue)
    · exact absurd hbc (by simpa [TrueAt, Holds, realize_lt, realizeTerm, R, ρ] using htrue)
    · simpa [TrueAt, Holds, realize_lt, realizeTerm, R, ρ] using htrue
  · intro a
    refine ⟨succF a, ?_⟩
    obtain ⟨l, hl, htrue⟩ := hm cSerial (by simp [clauses]) (fun _ => a)
    simp only [cSerial, List.mem_singleton] at hl
    subst hl
    simpa [TrueAt, Holds, realize_lt, realize_succ, realizeTerm, R, succF] using htrue

end StrictSerialOrder

namespace NonCommutativeSemigroupControl

inductive Const where | a | b deriving DecidableEq
inductive Var where | x | y | z deriving DecidableEq

abbrev sig : LPSignature where
  constants := Const
  vars := Var
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Unit
  functionArity := fun _ => 2

def mul (s t : Term sig) : Term sig := .app () ![s, t]

def clauses : Problem sig :=
  [ [.pos (.inr (mul (mul (.var .x) (.var .y)) (.var .z),
                 mul (.var .x) (mul (.var .y) (.var .z))))],
    [.neg (.inr (mul (.const .a) (.const .b), mul (.const .b) (.const .a)))] ]

/-- Left-zero 2-element semigroup on `Bool` (`x * y = x`, `a = false`, `b = true`). -/
@[instance_reducible] def leftZeroStruct : (language sig).Structure Bool where
  funMap
    | .constant .a, _ => false
    | .constant .b, _ => true
    | .function (), args => args 0
  RelMap
    | .relation r, _ => r.elim

/-- Negative control: although the convergent TRS quotient of `clauses` is infinite,
    the theory *does* admit a 2-element finite model. -/
theorem semigroup_has_finite_model :
    @Models sig clauses Bool leftZeroStruct := by
  let _ : (language sig).Structure Bool := leftZeroStruct
  intro c hc ρ
  simp only [clauses, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change realizeTerm ρ (mul (mul (.var .x) (.var .y)) (.var .z)) =
      realizeTerm ρ (mul (.var .x) (mul (.var .y) (.var .z)))
    rfl
  · refine ⟨_, List.mem_cons_self, ?_⟩
    change realizeTerm ρ (mul (.const .a) (.const .b)) ≠
      realizeTerm ρ (mul (.const .b) (.const .a))
    intro h
    exact Bool.false_ne_true h

end NonCommutativeSemigroupControl

/-! ## Axiom audit -/

#print axioms no_finite_model_of_inj_miss
#print axioms no_finite_model_of_cantor_pairing
#print axioms no_finite_model_of_strict_serial_order
#print axioms BicyclicMonoid.no_finite_model
#print axioms CantorPairing.no_finite_model
#print axioms StrictSerialOrder.no_finite_model
#print axioms NonCommutativeSemigroupControl.semigroup_has_finite_model

end Mettapedia.Logic.SaturatedModels.Obstruction
