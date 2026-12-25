module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.SelectedSuperposition
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SuperpositionLiftingOverlap
public import Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary

/-!
# Ground terms of the clocked theory and their path order

The signature of the clocked clauses, with the predicate `sep` read as a function into a truth
constant. The order is the lexicographic path order with precedence
`tt < p < l < step < run < h0 < h1 < z < s < sep`. On terms without `sep` and `tt` this is the
precedence `p < l < step < run < h0 < h1 < z < s` of the recorded prover run; putting `sep` on top
places every `sep` literal above every equation, as the prover's predicate levels do.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.TermOrders
open Mettapedia.Logic.SaturatedModels.UniversalMinskyBoundary
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition
open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses

inductive Con | tt | l | h0 | h1 | z
  deriving DecidableEq

inductive Fn | p | step | run | s | sep
  deriving DecidableEq

abbrev arity : Fn → ℕ
  | .p => 2 | .step => 1 | .run => 2 | .s => 1 | .sep => 1

abbrev sig : LPSignature.{0, 0, 0} where
  constants := Con
  vars := ℕ
  relationSymbols := Empty
  relationArity := fun e => e.elim
  functionSymbols := Fn
  functionArity := arity

abbrev T := GroundTerm sig

def prec : Con ⊕ Fn → ℕ
  | .inl .tt => 0 | .inr .p => 1 | .inl .l => 2 | .inr .step => 3 | .inr .run => 4
  | .inl .h0 => 5 | .inl .h1 => 6 | .inl .z => 7 | .inr .s => 8 | .inr .sep => 9

theorem prec_injective : Function.Injective prec := by
  rintro (a | a) (b | b) h <;> cases a <;> cases b <;> simp_all [prec]

def spec : LPOSpec sig := ⟨prec, prec_injective⟩

noncomputable instance : LinearOrder (GroundTerm sig) := lpoLinearOrder spec

instance : WellFoundedLT (GroundTerm sig) := lpoWellFoundedLT spec

theorem lt_iff_gt {a b : T} : a < b ↔ lpoGroundGt spec b a := Iff.rfl

instance : GroundSimplification sig where
  monotone f args i a h := by
    have := lpoGroundGt_app_update spec f (Function.update args i a) i (u := a) (v := args i) h
      (Function.update_self i a args)
    rwa [Function.update_idem, Function.update_eq_self] at this
  subterm f args i := lpoGroundGt_subterm spec f args i

/-! ## Term builders -/

abbrev Tt : T := .const .tt
abbrev L : T := .const .l
abbrev Z : T := .const .z
abbrev h0 : T := .const .h0
abbrev h1 : T := .const .h1
def P (a b : T) : T := .app .p ![a, b]
def St (x : T) : T := .app .step ![x]
def Rn (t x : T) : T := .app .run ![t, x]
def Sc (t : T) : T := .app .s ![t]
def Sp (x : T) : T := .app .sep ![x]

theorem P_inj {a b a' b' : T} (h : P a b = P a' b') : a = a' ∧ b = b' := by
  have := eq_of_heq (GroundTerm.app.inj h).2
  exact ⟨congrFun this 0, congrFun this 1⟩

theorem St_inj {x y : T} (h : St x = St y) : x = y :=
  congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0

theorem Rn_inj {t x t' x' : T} (h : Rn t x = Rn t' x') : t = t' ∧ x = x' := by
  have := eq_of_heq (GroundTerm.app.inj h).2
  exact ⟨congrFun this 0, congrFun this 1⟩

theorem Sc_inj {x y : T} (h : Sc x = Sc y) : x = y :=
  congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0

theorem Sp_inj {x y : T} (h : Sp x = Sp y) : x = y :=
  congrFun (eq_of_heq (GroundTerm.app.inj h).2) 0

/-- Trees as terms. -/
def emb : BTree → T
  | .leaf => L
  | .pair a b => P (emb a) (emb b)

/-- Instances of tree patterns by arbitrary terms. -/
def pat (θ : ℕ → T) : BPat → T
  | .var n => θ n
  | .leaf => L
  | .pair a b => P (pat θ a) (pat θ b)

theorem pat_ofTree (θ : ℕ → T) (t : BTree) : pat θ (BPat.ofTree t) = emb t := by
  induction t with
  | leaf => rfl
  | pair a b iha ihb => simp only [BPat.ofTree, pat, emb, iha, ihb]

theorem emb_injective : Function.Injective emb := by
  intro a
  induction a with
  | leaf => intro b h; cases b with
    | leaf => rfl
    | pair _ _ => simp [emb, P] at h
  | pair a a' iha iha' => intro b h; cases b with
    | leaf => simp [emb, P] at h
    | pair b b' =>
      have := P_inj h
      rw [iha this.1, iha' this.2]

/-- Terms without `sep` and without the truth constant. -/
def Data : T → Prop
  | .const c => c ≠ .tt
  | .app f args => f ≠ .sep ∧ ∀ i, Data (args i)

theorem data_P {a b : T} : Data (P a b) ↔ Data a ∧ Data b := by
  show (Fn.p ≠ Fn.sep ∧ ∀ i : Fin 2, Data (![a, b] i)) ↔ _
  rw [Fin.forall_fin_two]; simp

theorem data_St {x : T} : Data (St x) ↔ Data x := by
  show (Fn.step ≠ Fn.sep ∧ ∀ i : Fin 1, Data (![x] i)) ↔ _
  rw [Fin.forall_fin_one]; simp

theorem data_Rn {t x : T} : Data (Rn t x) ↔ Data t ∧ Data x := by
  show (Fn.run ≠ Fn.sep ∧ ∀ i : Fin 2, Data (![t, x] i)) ↔ _
  rw [Fin.forall_fin_two]; simp

theorem data_Sc {x : T} : Data (Sc x) ↔ Data x := by
  show (Fn.s ≠ Fn.sep ∧ ∀ i : Fin 1, Data (![x] i)) ↔ _
  rw [Fin.forall_fin_one]; simp

theorem not_data_Sp (x : T) : ¬ Data (Sp x) := fun h => h.1 rfl

theorem data_emb (t : BTree) : Data (emb t) := by
  induction t with
  | leaf => show Con.l ≠ Con.tt; decide
  | pair a b iha ihb => exact data_P.mpr ⟨iha, ihb⟩

theorem data_pat {θ : ℕ → T} (h : ∀ n, Data (θ n)) (a : BPat) : Data (pat θ a) := by
  induction a with
  | var n => exact h n
  | leaf => show Con.l ≠ Con.tt; decide
  | pair a b iha ihb => exact data_P.mpr ⟨iha, ihb⟩

theorem data_fill : ∀ (c : Ctx sig) (a : T), Data (c.fill a) → Data a
  | .hole, _, h => h
  | .app f args i inner, a, h => by
      have := h.2 i
      rw [Function.update_self] at this
      exact data_fill inner a this

theorem data_refill : ∀ (c : Ctx sig) {a b : T}, Data (c.fill a) → Data b → Data (c.fill b)
  | .hole, _, _, _, hb => hb
  | .app f args i inner, a, b, h, hb => by
      refine ⟨h.1, fun j => ?_⟩
      have := h.2 j
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self] at this ⊢
        exact data_refill inner this hb
      · rw [Function.update_of_ne hj] at this ⊢
        exact this

/-! ## Positions -/

theorem fill_const {c : Ctx sig} {a : T} {k : Con} (h : c.fill a = .const k) :
    c = .hole ∧ a = .const k := by
  cases c with
  | hole => exact ⟨rfl, h⟩
  | app f args i inner => cases h

theorem fill_app {c : Ctx sig} {a : T} {f : Fn} {ss : Fin (arity f) → T}
    (h : c.fill a = (.app f ss : T)) : (c = .hole ∧ a = (.app f ss : T)) ∨
      ∃ (i : Fin (arity f)) (d : Ctx sig), ss i = d.fill a ∧
        ∀ b, c.fill b = (.app f (Function.update ss i (d.fill b)) : T) := by
  cases c with
  | hole => exact Or.inl ⟨rfl, h⟩
  | app g args i inner =>
    have h' : (GroundTerm.app g (Function.update args i (inner.fill a)) : T) = .app f ss := h
    obtain ⟨rfl, hargs⟩ := GroundTerm.app.inj h'
    have e := eq_of_heq hargs
    refine Or.inr ⟨i, inner, ?_, fun b => ?_⟩
    · rw [← e]; exact Function.update_self i (inner.fill a) args
    · rw [← e]
      rw [Function.update_idem]
      rfl

theorem upd_one (a b : T) : Function.update ![a] 0 b = ![b] := by
  funext i; fin_cases i; rfl

theorem upd_two_0 (a b c : T) : Function.update ![a, b] 0 c = ![c, b] := by
  funext i; fin_cases i <;> rfl

theorem upd_two_1 (a b c : T) : Function.update ![a, b] 1 c = ![a, c] := by
  funext i; fin_cases i <;> rfl

theorem fill_St {c : Ctx sig} {a x : T} (h : c.fill a = St x) : (c = .hole ∧ a = St x) ∨
    ∃ d : Ctx sig, x = d.fill a ∧ ∀ b, c.fill b = St (d.fill b) := by
  rcases fill_app h with h | ⟨i, d, h1, h2⟩
  · exact Or.inl h
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact Or.inr ⟨d, h1, fun b => (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.step v : T)) (upd_one _ _))⟩

theorem fill_Sc {c : Ctx sig} {a x : T} (h : c.fill a = Sc x) : (c = .hole ∧ a = Sc x) ∨
    ∃ d : Ctx sig, x = d.fill a ∧ ∀ b, c.fill b = Sc (d.fill b) := by
  rcases fill_app h with h | ⟨i, d, h1, h2⟩
  · exact Or.inl h
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact Or.inr ⟨d, h1, fun b => (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.s v : T)) (upd_one _ _))⟩

theorem fill_Sp {c : Ctx sig} {a x : T} (h : c.fill a = Sp x) : (c = .hole ∧ a = Sp x) ∨
    ∃ d : Ctx sig, x = d.fill a ∧ ∀ b, c.fill b = Sp (d.fill b) := by
  rcases fill_app h with h | ⟨i, d, h1, h2⟩
  · exact Or.inl h
  · obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
    exact Or.inr ⟨d, h1, fun b => (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.sep v : T)) (upd_one _ _))⟩

theorem two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

theorem fill_Rn {c : Ctx sig} {a t x : T} (h : c.fill a = Rn t x) : (c = .hole ∧ a = Rn t x) ∨
    (∃ d : Ctx sig, t = d.fill a ∧ ∀ b, c.fill b = Rn (d.fill b) x) ∨
    ∃ d : Ctx sig, x = d.fill a ∧ ∀ b, c.fill b = Rn t (d.fill b) := by
  rcases fill_app h with h | ⟨i, d, h1, h2⟩
  · exact Or.inl h
  · rcases two_cases i with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, h1, fun b =>
        (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.run v : T)) (upd_two_0 _ _ _))⟩)
    · exact Or.inr (Or.inr ⟨d, h1, fun b =>
        (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.run v : T)) (upd_two_1 _ _ _))⟩)

theorem fill_P {c : Ctx sig} {a u v : T} (h : c.fill a = P u v) : (c = .hole ∧ a = P u v) ∨
    (∃ d : Ctx sig, u = d.fill a ∧ ∀ b, c.fill b = P (d.fill b) v) ∨
    ∃ d : Ctx sig, v = d.fill a ∧ ∀ b, c.fill b = P u (d.fill b) := by
  rcases fill_app h with h | ⟨i, d, h1, h2⟩
  · exact Or.inl h
  · rcases two_cases i with rfl | rfl
    · exact Or.inr (Or.inl ⟨d, h1, fun b =>
        (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.p v : T)) (upd_two_0 _ _ _))⟩)
    · exact Or.inr (Or.inr ⟨d, h1, fun b =>
        (h2 b).trans (congrArg (fun v => (GroundTerm.app Fn.p v : T)) (upd_two_1 _ _ _))⟩)

/-! ## Order facts -/

theorem app_lt_app' {f g : Fn} {ss : Fin (arity f) → T} {ts : Fin (arity g) → T}
    (h : prec (.inr g) < prec (.inr f)) (hj : ∀ j, ts j < (.app f ss : T)) :
    (.app g ts : T) < (.app f ss : T) := by
  rw [lt_iff_gt]; unfold lpoGroundGt
  exact Or.inr (Or.inl ⟨h, hj⟩)

theorem const_lt_app {d : Con} {f : Fn} {ss : Fin (arity f) → T}
    (h : prec (.inl d) < prec (.inr f)) : (.const d : T) < (.app f ss : T) := by
  rw [lt_iff_gt]; unfold lpoGroundGt; exact Or.inr h

theorem app_lt_const {c : Con} {g : Fn} {ts : Fin (arity g) → T}
    (h : prec (.inr g) < prec (.inl c)) (hj : ∀ j, ts j < (.const c : T)) :
    (.app g ts : T) < (.const c : T) := by
  rw [lt_iff_gt]; unfold lpoGroundGt; exact ⟨h, hj⟩

theorem const_lt_const {c d : Con} (h : prec (.inl c) < prec (.inl d)) :
    (.const c : T) < (.const d : T) := by
  rw [lt_iff_gt]; unfold lpoGroundGt; exact h

theorem lt_St (x : T) : x < St x := GroundSimplification.subterm (sig := sig) Fn.step ![x] 0
theorem lt_Sc (x : T) : x < Sc x := GroundSimplification.subterm (sig := sig) Fn.s ![x] 0
theorem lt_Sp (x : T) : x < Sp x := GroundSimplification.subterm (sig := sig) Fn.sep ![x] 0
theorem lt_Rn_left (t x : T) : t < Rn t x :=
  GroundSimplification.subterm (sig := sig) Fn.run ![t, x] 0
theorem lt_Rn_right (t x : T) : x < Rn t x :=
  GroundSimplification.subterm (sig := sig) Fn.run ![t, x] 1

theorem Rn_lt_left {t t' : T} (h : t < t') (x : T) : Rn t x < Rn t' x := by
  have := GroundSimplification.monotone (sig := sig) Fn.run ![t', x] 0 t h
  rwa [show Function.update ![t', x] 0 t = ![t, x] from upd_two_0 _ _ _] at this

theorem Rn_lt_right (t : T) {x x' : T} (h : x < x') : Rn t x < Rn t x' := by
  have := GroundSimplification.monotone (sig := sig) Fn.run ![t, x'] 1 x h
  rwa [show Function.update ![t, x'] 1 x = ![t, x] from upd_two_1 _ _ _] at this

theorem St_lt {x x' : T} (h : x < x') : St x < St x' := by
  have := GroundSimplification.monotone (sig := sig) Fn.step ![x'] 0 x h
  rwa [show Function.update ![x'] 0 x = ![x] from upd_one _ _] at this

theorem Sp_lt {x x' : T} (h : x < x') : Sp x < Sp x' := by
  have := GroundSimplification.monotone (sig := sig) Fn.sep ![x'] 0 x h
  rwa [show Function.update ![x'] 0 x = ![x] from upd_one _ _] at this

theorem P_lt_left {a a' : T} (h : a < a') (b : T) : P a b < P a' b := by
  have := GroundSimplification.monotone (sig := sig) Fn.p ![a', b] 0 a h
  rwa [show Function.update ![a', b] 0 a = ![a, b] from upd_two_0 _ _ _] at this

theorem P_lt_right (a : T) {b b' : T} (h : b < b') : P a b < P a b' := by
  have := GroundSimplification.monotone (sig := sig) Fn.p ![a, b'] 1 b h
  rwa [show Function.update ![a, b'] 1 b = ![a, b] from upd_two_1 _ _ _] at this

/-- Everything built from `p` and `l` over terms below `u` stays below `u`, if `u` starts with a
symbol above `l`. -/
theorem pat_lt {f : Fn} {ss : Fin (arity f) → T} (hf : 2 < prec (.inr f)) {θ : ℕ → T} :
    ∀ a : BPat, (∀ n, a.occurs n = true → θ n < (.app f ss : T)) → pat θ a < (.app f ss : T)
  | .var n, h => h n (by simp [BPat.occurs])
  | .leaf, _ => const_lt_app hf
  | .pair a b, h => by
      refine app_lt_app' (g := .p) (lt_trans (by decide) hf) ?_
      show ∀ j : Fin 2, ![pat θ a, pat θ b] j < _
      exact Fin.forall_fin_two.mpr
        ⟨pat_lt hf a fun n hn => h n (by simp [BPat.occurs, hn]),
         pat_lt hf b fun n hn => h n (by simp [BPat.occurs, hn])⟩

theorem emb_lt {f : Fn} {ss : Fin (arity f) → T} (hf : 2 < prec (.inr f)) (t : BTree) :
    emb t < (.app f ss : T) := by
  rw [← pat_ofTree (fun _ => L)]
  exact pat_lt hf _ fun n hn => by
    exfalso
    have : ∀ t : BTree, (BPat.ofTree t).occurs n = false := by
      intro t; induction t with
      | leaf => rfl
      | pair a b iha ihb => simp [BPat.ofTree, BPat.occurs, iha, ihb]
    rw [this] at hn; cases hn

theorem emb_lt_const {c : Con} (hc : 2 < prec (.inl c)) (t : BTree) : emb t < (.const c : T) := by
  induction t with
  | leaf => exact const_lt_const hc
  | pair a b iha ihb =>
    exact app_lt_const (lt_trans (by decide) hc) (Fin.forall_fin_two.mpr ⟨iha, ihb⟩)

/-- The value of an output constant: one step from the output tree. -/
def H (o : BTree) : T := St (emb o)

theorem data_H (o : BTree) : Data (H o) := data_St.mpr (data_emb o)

theorem H_injective {o o' : BTree} (h : H o = H o') : o = o' := emb_injective (St_inj h)

theorem H_lt_Rn (o : BTree) (t x : T) : H o < Rn t x :=
  app_lt_app' (g := .step) (by decide) (Fin.forall_fin_one.mpr (emb_lt (by decide) o))

theorem H_lt_h0 (o : BTree) : H o < h0 :=
  app_lt_const (g := .step) (by decide) (Fin.forall_fin_one.mpr (emb_lt_const (by decide) o))

theorem H_lt_h1 (o : BTree) : H o < h1 :=
  app_lt_const (g := .step) (by decide) (Fin.forall_fin_one.mpr (emb_lt_const (by decide) o))

theorem h0_lt_h1 : h0 < h1 := const_lt_const (by decide)

theorem St_lt_Rn {t x y : T} (h : y < Rn t x) : St y < Rn t x :=
  app_lt_app' (g := .step) (by decide) (Fin.forall_fin_one.mpr h)

theorem runs_decreasing (t x : T) : Rn t (St x) < Rn (Sc t) x := by
  rw [lt_iff_gt]; unfold Rn lpoGroundGt
  refine Or.inr (Or.inr ⟨rfl, ⟨(0 : Fin 2), fun k hk => absurd hk (Fin.not_lt_zero k), lt_Sc t⟩, ?_⟩)
  exact Fin.forall_fin_two.mpr ⟨(lt_Sc t).trans (lt_Rn_left _ _), St_lt_Rn (lt_Rn_right _ _)⟩

/-- Every data term is below every `sep` term. -/
theorem data_lt_Sp (x : T) : ∀ a : T, Data a → a < Sp x
  | .const c, _ => const_lt_app (by cases c <;> decide)
  | .app f ss, h => app_lt_app' (by have := h.1; cases f <;> simp_all [prec])
      fun j => data_lt_Sp x (ss j) (h.2 j)

theorem Tt_lt_Sp (x : T) : Tt < Sp x := const_lt_app (by decide)

#print axioms fill_app
#print axioms data_lt_Sp

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.Clauses
