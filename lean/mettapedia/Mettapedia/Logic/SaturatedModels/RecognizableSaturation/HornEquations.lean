module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances

/-!
# The clocked clauses written as equations

A Horn problem can be translated into unit equations with a function `ifeq x y a b`, read as "if
`x = y` then `a`, else `b`", and the single law `ifeq x x a b = a`: the clause `s = t → u = v` becomes
`ifeq s t u v = v`, predicates become functions into truth values, and the goal is `ff ≠ tt`
(Claessen and Smallbone, *Efficient encodings of first-order Horn formulas in equational logic*,
2018, first encoding).

A finite set of rewrite rules that terminates and is confluent on closed terms decides which closed
equations follow. For the clocked clauses of `machine` this cannot happen after the translation:

* every model of the equations with `ff ≠ tt` is a model of the clauses on the same carrier
  (`Equations.theory`), and every model of the clauses gives one (`encode_equations`);
* hence models with `ff ≠ tt` exist, but in every model with computable `p` and `sep` the two truth
  values coincide (`Equations.collapse`);
* the closed consequences of the equations have no computable normal form, already when only one of
  the two separator clauses is kept (`machine_equations`).
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-! ## The translation -/

/-- Interpretations of the function symbols that occur after the translation. -/
structure Algebra where
  D : Type
  l : D
  z : D
  h0 : D
  h1 : D
  tt : D
  ff : D
  p : D → D → D
  run : D → D → D
  s : D → D
  step : D → D
  sep : D → D
  ifeq : D → D → D → D → D

/-- The predicate `sep` holds where the function `sep` has the value `tt`. -/
def Algebra.horn (A : Algebra) : Structure where
  D := A.D
  l := A.l
  p := A.p
  z := A.z
  s := A.s
  h0 := A.h0
  h1 := A.h1
  step := A.step
  run := A.run
  sep x := A.sep x = A.tt

/-- The translated clauses. Equations are unchanged. In `c2` the inner condition is `sep x = tt`. -/
structure Equations (S : System) (k : Switches) (A : Algebra) : Prop extends Core S A.horn where
  run0 : ∀ x, A.run A.z x = x
  runs : ∀ t x, A.run (A.s t) x = A.run t (A.step x)
  runh0 : ∀ t, A.run t A.h0 = A.h0
  runh1 : ∀ t, A.run t A.h1 = A.h1
  same : ∀ x a b, A.ifeq x x a b = a
  dist : k.dist = true → A.ifeq A.h0 A.h1 A.ff A.tt = A.tt
  c1 : k.c1 = true → ∀ t x, A.ifeq (A.run t x) A.h0 (A.sep x) A.tt = A.tt
  c2 : k.c2 = true → ∀ t x,
    A.ifeq (A.run t x) A.h1 (A.ifeq (A.sep x) A.tt A.ff A.tt) A.tt = A.tt

variable {S : System} {k : Switches} {A : Algebra} {I : Structure}

/-- The part that does not need `ff ≠ tt`. -/
theorem Equations.weak (h : Equations S k A) : Theory S ⟨false, k.c1, false⟩ A.horn :=
  { h.toCore with
    run0 := h.run0
    runs := h.runs
    runh0 := h.runh0
    runh1 := h.runh1
    dist := fun hk => nomatch hk
    c1 := fun hk t x hx => by
      have e := h.c1 hk t x
      rw [show A.run t x = A.h0 from hx, h.same] at e
      exact e
    c2 := fun hk => nomatch hk }

/-- **Models of the equations are models of the clauses**, with the same carrier and functions. -/
theorem Equations.theory (h : Equations S k A) (hne : A.ff ≠ A.tt) : Theory S k A.horn :=
  { h.weak with
    dist := fun hk e => by
      have e' := h.dist hk
      rw [show A.h0 = A.h1 from e, h.same] at e'
      exact hne e'
    c1 := h.weak.c1
    c2 := fun hk t x hx hs => by
      have e := h.c2 hk t x
      rw [show A.run t x = A.h1 from hx, h.same, show A.sep x = A.tt from hs, h.same] at e
      exact hne e }

/-! ## From the clauses to the equations -/

open Classical in
/-- The outputs serve as truth values and `ifeq` is a case distinction. -/
noncomputable def encode (I : Structure) : Algebra where
  D := I.D
  l := I.l
  z := I.z
  h0 := I.h0
  h1 := I.h1
  tt := I.h0
  ff := I.h1
  p := I.p
  run := I.run
  s := I.s
  step := I.step
  sep x := if I.sep x then I.h0 else I.h1
  ifeq x y a b := if x = y then a else b

theorem encode_pattern (I : Structure) (ρ : ℕ → I.D) (a : BPat) :
    pattern (encode I).horn ρ a = pattern I ρ a := by
  induction a with
  | leaf => rfl
  | var n => rfl
  | pair a b ha hb => exact congrArg₂ I.p ha hb

theorem encode_term (I : Structure) (t : BTree) : term (encode I).horn t = term I t := by
  induction t with
  | leaf => rfl
  | pair a b ha hb => exact congrArg₂ I.p ha hb

theorem encode_equations (h : Theory S k I) : Equations S k (encode I) where
  st0 := h.st0
  st1 := h.st1
  rule r hr ρ := (congrArg I.step (encode_pattern I ρ r.1)).trans
    ((h.rule r hr ρ).trans (encode_pattern I ρ r.2).symm)
  halt0 := (congrArg I.step (encode_term I _)).trans h.halt0
  halt1 := (congrArg I.step (encode_term I _)).trans h.halt1
  run0 := h.run0
  runs := h.runs
  runh0 := h.runh0
  runh1 := h.runh1
  same _ _ _ := ite_eq_left rfl
  dist hk := ite_eq_right (h.dist hk)
  c1 hk t x := by
    by_cases hx : I.run t x = I.h0
    · exact (ite_eq_left hx).trans (ite_eq_left (h.c1 hk t x hx))
    · exact ite_eq_right hx
  c2 hk t x := by
    by_cases hx : I.run t x = I.h1
    · refine (ite_eq_left hx).trans ?_
      have hs : (encode I).sep x = I.h1 := ite_eq_right (h.c2 hk t x hx)
      show (encode I).ifeq ((encode I).sep x) I.h0 I.h1 I.h0 = I.h0
      rw [hs]
      by_cases e : I.h1 = I.h0
      · exact (ite_eq_left e).trans e
      · exact ite_eq_right e
    · exact ite_eq_right hx

theorem encode_ne (h : I.h0 ≠ I.h1) : (encode I).ff ≠ (encode I).tt := h.symm

theorem encode_sep (h : I.h0 ≠ I.h1) (x : I.D) : (encode I).sep x = (encode I).tt ↔ I.sep x := by
  constructor
  · intro hx
    by_contra hn
    exact h (hx.symm.trans (ite_eq_right hn))
  · exact fun hx => ite_eq_left hx

/-- The equations are satisfiable with `ff ≠ tt` for every deterministic system. -/
theorem exists_algebra (hS : S.Deterministic) (k : Switches) :
    ∃ A, Equations S k A ∧ A.ff ≠ A.tt := by
  obtain ⟨I, hI⟩ := exists_model hS ⟨true, k.c1, k.c2⟩
  exact ⟨encode I, encode_equations { hI with dist := fun _ => hI.dist rfl, c1 := hI.c1, c2 := hI.c2 },
    encode_ne (hI.dist rfl)⟩

/-! ## No computable model -/

/-- **Computable models of the equations identify the truth values.** -/
theorem Equations.collapse {d : Bool} (hS : ¬ Separable S) (h : Equations S ⟨d, true, true⟩ A)
    [Primcodable A.D] (hp : Computable₂ A.p) (hs : Computable A.sep) : A.ff = A.tt := by
  by_contra hne
  have : DecidableEq A.D := Encodable.decidableEqOfEncodable A.D
  have hsep : ComputablePred fun x : A.D => A.sep x = A.tt :=
    ComputablePred.computable_iff.mpr ⟨fun x => decide (A.sep x = A.tt),
      Primrec.eq.decide.to_comp.comp hs (Computable.const A.tt), by funext x; simp⟩
  exact hS (@Theory.separable _ _ _ (h.theory hne) (inferInstanceAs (Primcodable A.D)) hp hsep)

/-! ## Closed terms -/

inductive Closed
  | l | z | h0 | h1 | tt | ff
  | p (a b : Closed)
  | run (a b : Closed)
  | s (a : Closed)
  | step (a : Closed)
  | sep (a : Closed)
  | ifeq (a b c d : Closed)

namespace Closed

def code : Closed → ℕ
  | l => 0
  | z => 1
  | h0 => 2
  | h1 => 3
  | tt => 4
  | ff => 5
  | p a b => 6 * Nat.pair (code a) (code b) + 6
  | run a b => 6 * Nat.pair (code a) (code b) + 7
  | s a => 6 * code a + 8
  | step a => 6 * code a + 9
  | sep a => 6 * code a + 10
  | ifeq a b c d => 6 * Nat.pair (Nat.pair (code a) (code b)) (Nat.pair (code c) (code d)) + 11

/-- One layer of the inverse, with the decoder of smaller numbers as an argument. -/
def layer (f : ℕ → Closed) : ℕ → Closed
  | 0 => l
  | 1 => z
  | 2 => h0
  | 3 => h1
  | 4 => tt
  | 5 => ff
  | n + 6 =>
    if n % 6 = 0 then p (f (n / 6).unpair.1) (f (n / 6).unpair.2)
    else if n % 6 = 1 then run (f (n / 6).unpair.1) (f (n / 6).unpair.2)
    else if n % 6 = 2 then s (f (n / 6))
    else if n % 6 = 3 then step (f (n / 6))
    else if n % 6 = 4 then sep (f (n / 6))
    else ifeq (f (n / 6).unpair.1.unpair.1) (f (n / 6).unpair.1.unpair.2)
      (f (n / 6).unpair.2.unpair.1) (f (n / 6).unpair.2.unpair.2)

/-- The inverse with a bound on the depth. -/
def ofCode : ℕ → ℕ → Closed
  | 0, _ => l
  | m + 1, n => layer (ofCode m) n

theorem code_layer {f : ℕ → Closed} {n : ℕ} (h : ∀ m < n, code (f m) = m) :
    code (layer f n) = n := by
  match n, h with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | n + 6, h =>
    have hd : n / 6 ≤ n := Nat.div_le_self n 6
    have h1 := Nat.unpair_left_le (n / 6)
    have h2 := Nat.unpair_right_le (n / 6)
    have h11 := Nat.unpair_left_le (n / 6).unpair.1
    have h12 := Nat.unpair_right_le (n / 6).unpair.1
    have h21 := Nat.unpair_left_le (n / 6).unpair.2
    have h22 := Nat.unpair_right_le (n / 6).unpair.2
    have hm := Nat.div_add_mod n 6
    have hl := Nat.mod_lt n (show 0 < 6 by decide)
    simp only [layer]
    split_ifs <;>
      simp only [code, h _ (show (n / 6).unpair.1 < n + 6 by omega),
        h _ (show (n / 6).unpair.2 < n + 6 by omega), h _ (show n / 6 < n + 6 by omega),
        h _ (show (n / 6).unpair.1.unpair.1 < n + 6 by omega),
        h _ (show (n / 6).unpair.1.unpair.2 < n + 6 by omega),
        h _ (show (n / 6).unpair.2.unpair.1 < n + 6 by omega),
        h _ (show (n / 6).unpair.2.unpair.2 < n + 6 by omega), Nat.pair_unpair] <;>
      omega

theorem code_ofCode : ∀ {m n : ℕ}, n < m → code (ofCode m n) = n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, _, h => code_layer fun _ hk => code_ofCode (Nat.lt_of_lt_of_le hk (Nat.le_of_lt_succ h))

private theorem of_layer {a b c : ℕ} (h : 6 * a + c = 6 * b + c) : a = b :=
  Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)

theorem code_injective : Function.Injective code := by
  intro a
  induction a with
  | l | z | h0 | h1 | tt | ff => intro b h; cases b <;> simp only [code] at h <;> first | rfl | omega
  | p a b iha ihb | run a b iha ihb =>
    intro c h
    cases c <;> simp only [code] at h <;> first
      | omega
      | (obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp (of_layer h)
         rw [iha h1, ihb h2])
  | s a iha | step a iha | sep a iha =>
    intro c h
    cases c <;> simp only [code] at h <;> first
      | omega
      | rw [iha (of_layer h)]
  | ifeq a b c d iha ihb ihc ihd =>
    intro e h
    cases e <;> simp only [code] at h <;> first
      | omega
      | (obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.mp (of_layer h)
         obtain ⟨h3, h4⟩ := Nat.pair_eq_pair.mp h1
         obtain ⟨h5, h6⟩ := Nat.pair_eq_pair.mp h2
         rw [iha h3, ihb h4, ihc h5, ihd h6])

/-- Closed terms and natural numbers. -/
def equiv : Closed ≃ ℕ where
  toFun := code
  invFun n := ofCode (n + 1) n
  left_inv _ := code_injective (code_ofCode (Nat.lt_succ_self _))
  right_inv n := code_ofCode (Nat.lt_succ_self n)

instance : Primcodable Closed := Primcodable.ofEquiv ℕ equiv

theorem primrec_code : Primrec code := Primrec.of_equiv (e := equiv)

theorem primrec_of_code {α : Type} [Primcodable α] {f : α → Closed}
    (h : Primrec fun a => code (f a)) : Primrec f :=
  (Primrec.of_equiv_iff equiv).mp h

theorem primrec_p : Primrec₂ Closed.p :=
  primrec_of_code (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec₂.natPair.comp (primrec_code.comp Primrec.fst) (primrec_code.comp Primrec.snd)))
    (Primrec.const 6))

theorem primrec_sep : Primrec Closed.sep :=
  primrec_of_code (Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 6) primrec_code) (Primrec.const 10))

/-- The term `ifeq a tt ff tt`: "`a` is not `tt`". -/
def isFalse (a : Closed) : Closed := .ifeq a .tt .ff .tt

theorem primrec_isFalse : Primrec isFalse :=
  primrec_of_code (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec₂.natPair.comp (Primrec₂.natPair.comp primrec_code (Primrec.const (code .tt)))
      (Primrec.const (Nat.pair (code .ff) (code .tt))))) (Primrec.const 11))

/-- Trees as closed terms. -/
def ofTree : BTree → Closed
  | .leaf => .l
  | .pair a b => .p (ofTree a) (ofTree b)

theorem computable_ofTree : Computable ofTree :=
  computable_treeRec primrec_p.to_comp rfl fun _ _ => rfl

end Closed

def Algebra.eval (A : Algebra) : Closed → A.D
  | .l => A.l
  | .z => A.z
  | .h0 => A.h0
  | .h1 => A.h1
  | .tt => A.tt
  | .ff => A.ff
  | .p a b => A.p (A.eval a) (A.eval b)
  | .run a b => A.run (A.eval a) (A.eval b)
  | .s a => A.s (A.eval a)
  | .step a => A.step (A.eval a)
  | .sep a => A.sep (A.eval a)
  | .ifeq a b c d => A.ifeq (A.eval a) (A.eval b) (A.eval c) (A.eval d)

theorem Algebra.eval_ofTree (A : Algebra) (t : BTree) : A.eval (.ofTree t) = term A.horn t := by
  induction t with
  | leaf => rfl
  | pair a b ha hb => exact congrArg₂ A.p ha hb

/-! ## Closed consequences -/

/-- The closed equation `a = b` holds in every model of the equations. -/
def Valid (S : System) (k : Switches) (a b : Closed) : Prop :=
  ∀ A, Equations S k A → A.eval a = A.eval b

/-- The equations prove `sep x = tt` exactly for the trees that reach the first output. -/
theorem valid_sep_iff (hS : S.Deterministic) (hk : k.c1 = true) (x : BTree) :
    Valid S k (.sep (.ofTree x)) .tt ↔ S.Reach x S.out0 := by
  constructor
  · intro h
    have hm : Theory S ⟨true, k.c1, k.c2⟩ (data S fun x => S.Reach x S.out0) :=
      (data_theory_iff hS _ _).mpr ⟨fun _ _ h => h, fun _ _ h1 h0 => hS.not_both h0 h1⟩
    have e := h _ (encode_equations (k := k) { hm with dist := fun _ => hm.dist rfl, c1 := hm.c1, c2 := hm.c2 })
    have e' := (encode_sep (hm.dist rfl) _).mp e
    rw [Algebra.eval_ofTree, encode_term, data_term] at e'
    exact e'
  · intro hr A hA
    show A.sep (A.eval _) = A.tt
    rw [Algebra.eval_ofTree]
    exact hA.weak.sep_of_reach hk hr

/-- They prove `ifeq (sep x) tt ff tt = tt` exactly for the trees that reach the second output. -/
theorem valid_isFalse_iff (hS : S.Deterministic) (hk : k.c2 = true) (x : BTree) :
    Valid S k (.isFalse (.sep (.ofTree x))) .tt ↔ S.Reach x S.out1 := by
  constructor
  · intro h
    by_contra hx
    have hm : Theory S ⟨true, k.c1, k.c2⟩ (data S fun x => ¬ S.Reach x S.out1) :=
      (data_theory_iff hS _ _).mpr ⟨fun _ _ h0 h1 => hS.not_both h0 h1, fun _ _ h1 hn => hn h1⟩
    have e := h _ (encode_equations (k := k) { hm with dist := fun _ => hm.dist rfl, c1 := hm.c1, c2 := hm.c2 })
    have hs : (encode (data S fun x => ¬ S.Reach x S.out1)).eval (.sep (.ofTree x)) =
        (encode (data S fun x => ¬ S.Reach x S.out1)).tt := by
      refine (encode_sep (hm.dist rfl) _).mpr ?_
      rw [Algebra.eval_ofTree, encode_term, data_term]
      exact hx
    refine encode_ne (hm.dist rfl) (Eq.trans ?_ e)
    show _ = (encode _).ifeq ((encode _).eval (.sep (.ofTree x))) _ _ _
    rw [hs]
    exact (ite_eq_left rfl).symm
  · intro hr A hA
    have hw := hA.weak
    obtain ⟨n, hn⟩ := hw.toCore.hits1 hr
    have e := hA.c2 hk (A.s^[n] A.z) (term A.horn x)
    rw [show A.run (A.s^[n] A.z) (term A.horn x) = A.h1 from (hw.run_ticks n _).trans hn,
      hA.same] at e
    show A.ifeq (A.sep (A.eval _)) A.tt A.ff A.tt = A.tt
    rw [Algebra.eval_ofTree]
    exact e

/-- The trees reaching the second output are not computable along a hard list of questions either. -/
theorem reach1_not_computable (hS : S.Deterministic) {q : ℕ → BTree} (hq : InseparableAlong S q) :
    ¬ ComputablePred fun e => S.Reach (q e) S.out1 := fun h =>
  hq ⟨fun e => ¬ S.Reach (q e) S.out1, h.not, fun _ h0 h1 => hS.not_both h0 h1, fun _ h1 hn => hn h1⟩

/-- **The closed consequences have no computable normal form.** One separator clause is enough,
although the clauses then have computable models. -/
theorem no_normal_form (hS : S.Deterministic) {q : ℕ → BTree} (hc : Computable q)
    (hq : InseparableAlong S q) (hk : k.c1 = true ∨ k.c2 = true) :
    ¬ ∃ nf : Closed → ℕ, Computable nf ∧ ∀ a b, nf a = nf b ↔ Valid S k a b := by
  rintro ⟨nf, hnf, h⟩
  have key : ∀ {t : ℕ → Closed}, Computable t → ComputablePred fun e => Valid S k (t e) .tt :=
    fun {t} ht => ComputablePred.computable_iff.mpr ⟨fun e => decide (nf (t e) = nf .tt),
      Primrec.eq.decide.to_comp.comp (hnf.comp ht) (Computable.const _), by
        funext e; simp [h]⟩
  have hsep : Computable fun e => Closed.sep (.ofTree (q e)) :=
    Closed.primrec_sep.to_comp.comp (Closed.computable_ofTree.comp hc)
  rcases hk with hk | hk
  · exact least_sep_not_computable hS hq
      ((key hsep).of_eq fun e => valid_sep_iff hS hk (q e))
  · exact reach1_not_computable hS hq
      ((key (Closed.primrec_isFalse.to_comp.comp hsep)).of_eq fun e => valid_isFalse_iff hS hk (q e))

/-- **The universal machine as equations.** Models with `ff ≠ tt` exist. With both separator clauses
none has computable `p` and `sep`. With at least one of them no computable normal form decides the
closed consequences, so no finite, terminating and confluent set of rules has the same ones. -/
theorem machine_equations :
    (∀ k, ∃ A, Equations machine k A ∧ A.ff ≠ A.tt) ∧
    (∀ (d : Bool) (A : Algebra) (_ : Primcodable A.D), Equations machine ⟨d, true, true⟩ A →
      Computable₂ A.p → Computable A.sep → A.ff = A.tt) ∧
    ∀ k : Switches, k.c1 = true ∨ k.c2 = true →
      ¬ ∃ nf : Closed → ℕ, Computable nf ∧ ∀ a b, nf a = nf b ↔ Valid machine k a b := by
  refine ⟨exists_algebra machine_deterministic,
    fun d A _ h hp hs => h.collapse machine_not_separable hp hs, fun k hk => ?_⟩
  obtain ⟨c, hc⟩ := exists_hard_queries
  exact no_normal_form machine_deterministic (primrec_query c).to_comp hc hk

#print axioms Equations.theory
#print axioms encode_equations
#print axioms valid_sep_iff
#print axioms valid_isFalse_iff
#print axioms machine_equations

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine
