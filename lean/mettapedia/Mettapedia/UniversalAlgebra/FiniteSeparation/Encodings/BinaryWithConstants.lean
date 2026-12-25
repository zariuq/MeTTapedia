module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.StrictModels

/-!
# The machine rules in one binary operation with constants

The fixed 38-rule system `RS` of `FixedRewriteSystem` is curried into a signature with a
single binary operation `ap` and one constant `k s` for every source symbol `s`:

    enc (s(t₁, …, tₙ)) = ap(… ap(ap(k s, enc t₁), enc t₂) …, enc tₙ).

The 38 identities `BS` are the encodings of the rules of `RS`. For every `e` the two terms
`enc (inputT C e)` and `enc accT` are distinct normal forms of `BS` read as a rewrite system,
some (infinite) model of `BS` separates them, and "some finite model of `BS` keeps them apart"
is not a computable predicate of `e`.

* **Every model of `BS` is a model of `RS`**, through derived operations (`BAlg.src`). So the
  accepting case transfers without any assumption on the model: tag collisions, junk
  elements and degenerate interpretations are all covered.
* **Every strict model of `RS` extends to a model of `BS`** (`curried_models`), finite if the
  source model is. The carrier adds the proper partial applications `(s, a₁ … aᵢ)` with
  `i < ar s`. A guard tag passes a partial application through unchanged; any other partial
  application, fed a partial application, gives `⊥`, and values never act. The model of a
  rejecting run is strict and finite, so the rejecting case transfers; the normal-form model
  of `StrictModels` is strict and separates every input from `acc`, so some model of `BS` does the same.

The laws contain constants (one per source symbol), so this is not yet the constant-free
setting; see `Encodings.BinaryConstantFree`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryWithConstants

open FixedRewriteSystem Relation Turing.ToPartrec

/-! ## 1. The source signature is finite -/

def plainSyms : Fin 20 → MSym := ![.z, .suc, .nil, .cons, .zero', .succ, .tail, .ccons, .ccomp,
  .ccase, .cfix, .khalt, .kcons1, .kcons2, .kcomp, .kfix, .N, .R, .hnil, .acc]

def symOf : Fin 20 ⊕ Fin 18 ⊕ Fin 19 ⊕ Fin 19 → MSym
  | .inl i => plainSyms i
  | .inr (.inl ρ) => .h ρ
  | .inr (.inr (.inl ρ)) => .f ρ
  | .inr (.inr (.inr ρ)) => .g ρ

theorem symOf_surjective : Function.Surjective symOf := by
  intro s
  cases s with
  | z => exact ⟨.inl 0, rfl⟩
  | suc => exact ⟨.inl 1, rfl⟩
  | nil => exact ⟨.inl 2, rfl⟩
  | cons => exact ⟨.inl 3, rfl⟩
  | zero' => exact ⟨.inl 4, rfl⟩
  | succ => exact ⟨.inl 5, rfl⟩
  | tail => exact ⟨.inl 6, rfl⟩
  | ccons => exact ⟨.inl 7, rfl⟩
  | ccomp => exact ⟨.inl 8, rfl⟩
  | ccase => exact ⟨.inl 9, rfl⟩
  | cfix => exact ⟨.inl 10, rfl⟩
  | khalt => exact ⟨.inl 11, rfl⟩
  | kcons1 => exact ⟨.inl 12, rfl⟩
  | kcons2 => exact ⟨.inl 13, rfl⟩
  | kcomp => exact ⟨.inl 14, rfl⟩
  | kfix => exact ⟨.inl 15, rfl⟩
  | N => exact ⟨.inl 16, rfl⟩
  | R => exact ⟨.inl 17, rfl⟩
  | hnil => exact ⟨.inl 18, rfl⟩
  | acc => exact ⟨.inl 19, rfl⟩
  | h ρ => exact ⟨.inr (.inl ρ), rfl⟩
  | f ρ => exact ⟨.inr (.inr (.inl ρ)), rfl⟩
  | g ρ => exact ⟨.inr (.inr (.inr ρ)), rfl⟩

instance : Finite MSym := Finite.of_surjective symOf symOf_surjective

theorem ar_le (s : MSym) : MSym.ar s ≤ 8 := by
  cases s <;> simp [MSym.ar]

/-! ## 2. The binary signature, the encoding and the 38 identities -/

/-- Ground terms: one binary operation `ap` and a constant for every source symbol. -/
inductive BT : Type
  | k (s : MSym) : BT
  | ap (a b : BT) : BT
  deriving DecidableEq

/-- Patterns: the same with variables. -/
inductive BP : Type
  | var (n : ℕ) : BP
  | k (s : MSym) : BP
  | ap (a b : BP) : BP

/-- Currying a ground term. -/
def enc : T → BT
  | .app s args => (List.ofFn fun i => enc (args i)).foldl BT.ap (BT.k s)

/-- Currying a pattern. -/
def encP : PT → BP
  | .var n => .var n
  | .app s ps => (List.ofFn fun i => encP (ps i)).foldl BP.ap (BP.k s)

/-- The 38 identities: the encodings of the rules of `RS`. -/
def BS : List (BP × BP) := RS.map fun ρ => (encP ρ.lhs, encP ρ.rhs)

theorem BS_length : BS.length = 38 := by simp [BS, RS_length]

/-- An algebra for the binary signature. -/
structure BAlg (D : Type) where
  op : D → D → D
  cst : MSym → D

namespace BAlg

variable {D : Type} (I : BAlg D)

def ev : BT → D
  | .k s => I.cst s
  | .ap a b => I.op (ev a) (ev b)

def evP (α : ℕ → D) : BP → D
  | .var n => α n
  | .k s => I.cst s
  | .ap a b => I.op (evP α a) (evP α b)

/-- The source algebra of derived (curried) operations. -/
def src : Alg msig D := ⟨fun s args => (List.ofFn args).foldl I.op (I.cst s)⟩

theorem evP_foldl (α : ℕ → D) (h : BP) (l : List BP) :
    I.evP α (l.foldl BP.ap h) = (l.map (I.evP α)).foldl I.op (I.evP α h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, evP]

theorem ev_foldl (h : BT) (l : List BT) :
    I.ev (l.foldl BT.ap h) = (l.map I.ev).foldl I.op (I.ev h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, ev]

theorem evP_encP (α : ℕ → D) : ∀ p : PT, I.evP α (encP p) = I.src.evalP α p
  | .var n => rfl
  | .app s ps => by
      have ih : ∀ i, I.evP α (encP (ps i)) = I.src.evalP α (ps i) := fun i => evP_encP α (ps i)
      rw [encP, evP_foldl, List.map_ofFn]
      simp only [Alg.evalP, src, evP]
      congr 1
      exact congrArg List.ofFn (funext fun i => ih i)

theorem ev_enc : ∀ t : T, I.ev (enc t) = I.src.evalG t
  | .app s args => by
      have ih : ∀ i, I.ev (enc (args i)) = I.src.evalG (args i) := fun i => ev_enc (args i)
      rw [enc, ev_foldl, List.map_ofFn]
      simp only [Alg.evalG, src, ev]
      congr 1
      exact congrArg List.ofFn (funext fun i => ih i)

end BAlg

/-- `I` satisfies all 38 identities. -/
def BModels {D : Type} (I : BAlg D) : Prop :=
  ∀ r ∈ BS, ∀ α : ℕ → D, I.evP α r.1 = I.evP α r.2

/-- Some finite model of the 38 identities keeps `s` and `t` apart. -/
def FinSepB (s t : BT) : Prop :=
  ∃ (D : Type) (_ : Finite D) (I : BAlg D), BModels I ∧ I.ev s ≠ I.ev t

/-! ## 3. Every model of `BS` is a model of `RS` (derived operations) -/

theorem models_src {D : Type} (I : BAlg D) (h : BModels I) : Models RS I.src := by
  intro ρ hρ α
  rw [← I.evP_encP, ← I.evP_encP]
  exact h _ (List.mem_map.mpr ⟨ρ, hρ, rfl⟩) α

/-- If every finite model of `RS` identifies `t` and `u`, so does every finite model of `BS`. -/
theorem not_finSepB_of_not_finSep {t u : T} (h : ¬ FinSep RS t u) : ¬ FinSepB (enc t) (enc u) := by
  rintro ⟨D, hD, I, hI, hne⟩
  exact h ⟨D, hD, I.src, models_src I hI, by rwa [← I.ev_enc, ← I.ev_enc]⟩

/-! ## 4. The curried model of a strict source model -/

/-- Elements: values of the source model, or partial applications. -/
inductive Cur (D : Type) : Type
  | val (d : D) : Cur D
  | pap (s : MSym) (l : List D) : Cur D

namespace Cur

variable {D : Type}

def isVal : Cur D → Bool
  | .val _ => true
  | .pap _ _ => false

def get (bot : D) : Cur D → D
  | .val d => d
  | .pap _ _ => bot

/-- Proper elements: values, and partial applications with fewer arguments than the arity. -/
def ok : Cur D → Prop
  | .val _ => True
  | .pap s l => l.length < MSym.ar s

end Cur

section Model

variable {D : Type} (A : Alg msig D) (bot : D)

/-- The binary operation. A partial application fed a value collects it, or completes to the
source operation. A guard tag passes a partial application through; any other partial
application fed a partial application gives `⊥`; values never act. -/
def curOp : Cur D → Cur D → Cur D
  | .val _, _ => .val bot
  | .pap s l, .val d =>
      if l.length + 1 < MSym.ar s then .pap s (l ++ [d])
      else .val (A.fn s fun i => (l ++ [d]).getD i bot)
  | .pap s _, .pap s' l' => if isGuard s then .pap s' l' else .val bot

/-- The constants: nullary symbols are values, all other symbols are empty partial applications. -/
def curCst (s : MSym) : Cur D :=
  if MSym.ar s = 0 then .val (A.fn s fun _ => bot) else .pap s []

theorem curOp_ok (x y : Cur D) (hx : x.ok) (hy : y.ok) : (curOp A bot x y).ok := by
  cases x with
  | val d => trivial
  | pap s l =>
      cases y with
      | val d =>
          simp only [curOp]
          split_ifs with hl
          · simpa [Cur.ok] using hl
          · trivial
      | pap s' l' =>
          simp only [curOp]
          split_ifs
          · exact hy
          · trivial

theorem curCst_ok (s : MSym) : (curCst A bot s).ok := by
  simp only [curCst]
  split_ifs with h
  · trivial
  · simp only [Cur.ok, List.length_nil]
    omega

/-- The carrier of the curried model. -/
abbrev CG (D : Type) := {x : Cur D // x.ok}

/-- The curried model as an algebra for the binary signature. -/
def curAlg : BAlg (CG D) where
  op x y := ⟨curOp A bot x.1 y.1, curOp_ok A bot x.1 y.1 x.2 y.2⟩
  cst s := ⟨curCst A bot s, curCst_ok A bot s⟩

theorem fold_val (l : List (Cur D)) (d : D) :
    l.foldl (curOp A bot) (.val d) = .val (if l = [] then d else bot) := by
  induction l generalizing d with
  | nil => simp
  | cons y l ih => simp [List.foldl_cons, curOp, ih]

/-- Feeding the remaining arguments to a partial application of a non-guard symbol. -/
theorem fold_pap (s : MSym) (hs : isGuard s = false) : ∀ (rest : List (Cur D)) (l : List D),
    l.length + rest.length = MSym.ar s → l.length < MSym.ar s →
    rest.foldl (curOp A bot) (.pap s l) =
      if rest.all Cur.isVal then .val (A.fn s fun i => (l ++ rest.map (Cur.get bot)).getD i bot)
      else .val bot
  | [], l, h1, h2 => by simp at h1; omega
  | y :: rest, l, h1, h2 => by
      cases y with
      | val d =>
          simp only [List.foldl_cons, curOp]
          by_cases hr : rest = []
          · subst hr
            simp only [List.length_nil, List.length_cons] at h1
            have : ¬ (l.length + 1 < MSym.ar s) := by omega
            simp [this, Cur.isVal, Cur.get]
          · have hpos : 0 < rest.length := List.length_pos_of_ne_nil hr
            simp only [List.length_cons] at h1
            have hlt : l.length + 1 < MSym.ar s := by omega
            rw [ite_eq_left hlt, fold_pap s hs rest (l ++ [d]) (by simp; omega) (by simpa using hlt)]
            simp [Cur.isVal, Cur.get, List.append_assoc]
      | pap s' l' =>
          simp only [List.foldl_cons, curOp, hs, Bool.false_eq_true, ↓reduceIte]
          rw [fold_val]
          simp [Cur.isVal]

theorem fold_sub (l : List (CG D)) (x : CG D) :
    (l.foldl (curAlg A bot).op x).1 = (l.map Subtype.val).foldl (curOp A bot) x.1 := by
  induction l generalizing x with
  | nil => rfl
  | cons y l ih => simp only [List.foldl_cons, List.map_cons, ih]; rfl

theorem curOp_guard_val (s : MSym) (h1 : MSym.ar s = 1) (d : D) :
    curOp A bot (.pap s []) (.val d) = .val (A.fn s fun _ => d) := by
  simp only [curOp]
  rw [ite_eq_right (by simp [h1])]
  congr 2
  funext i
  have : (i : ℕ) = 0 := by have := i.2; omega
  simp [this]

theorem curOp_guard_pap (s : MSym) (hs : isGuard s = true) (s' : MSym) (l : List D) :
    curOp A bot (.pap s []) (.pap s' l) = .pap s' l := by
  simp [curOp, hs]

/-- A guard acts through the source model on values and passes partial applications. -/
theorem src_fn_f (a : Fin 19) (y : Fin 1 → CG D) :
    ((curAlg A bot).src.fn (.f a) y).1 =
      if (y 0).1.isVal then .val (A.fn (.f a) fun _ => (y 0).1.get bot) else (y 0).1 := by
  simp only [BAlg.src]
  rw [fold_sub]
  have hc : ((curAlg A bot).cst (.f a)).1 = .pap (.f a) [] := by simp [curAlg, curCst, MSym.ar]
  have hl : (List.ofFn y).map Subtype.val = [(y 0).1] := by simp [List.ofFn_succ]
  rw [hl, hc]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize (y 0).1 = z
  cases z with
  | val d => rw [curOp_guard_val A bot (.f a) rfl d]; simp [Cur.isVal, Cur.get]
  | pap s l => rw [curOp_guard_pap A bot (.f a) rfl]; simp [Cur.isVal]

theorem src_fn_g (a : Fin 19) (y : Fin 1 → CG D) :
    ((curAlg A bot).src.fn (.g a) y).1 =
      if (y 0).1.isVal then .val (A.fn (.g a) fun _ => (y 0).1.get bot) else (y 0).1 := by
  simp only [BAlg.src]
  rw [fold_sub]
  have hc : ((curAlg A bot).cst (.g a)).1 = .pap (.g a) [] := by simp [curAlg, curCst, MSym.ar]
  have hl : (List.ofFn y).map Subtype.val = [(y 0).1] := by simp [List.ofFn_succ]
  rw [hl, hc]
  simp only [List.foldl_cons, List.foldl_nil]
  generalize (y 0).1 = z
  cases z with
  | val d => rw [curOp_guard_val A bot (.g a) rfl d]; simp [Cur.isVal, Cur.get]
  | pap s l => rw [curOp_guard_pap A bot (.g a) rfl]; simp [Cur.isVal]

theorem getD_ofFn {n : ℕ} (f : Fin n → D) (i : Fin n) : (List.ofFn f).getD i bot = f i := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.2]

/-- The derived operation of a non-guard symbol: the source operation on values, `⊥` as soon
as some argument is a partial application. -/
theorem src_fn_plain (s : MSym) (hs : isGuard s = false) (y : Fin (MSym.ar s) → CG D) :
    ((curAlg A bot).src.fn s y).1 =
      if ∀ i, (y i).1.isVal = true then .val (A.fn s fun i => (y i).1.get bot) else .val bot := by
  simp only [BAlg.src]
  rw [fold_sub]
  by_cases har : MSym.ar s = 0
  · have hnil : List.ofFn y = [] := by
      rw [List.ofFn_eq_nil_iff]; exact har
    have hall : ∀ i : Fin (MSym.ar s), (y i).1.isVal = true := fun i => absurd i.2 (by omega)
    rw [hnil, ite_eq_left hall]
    simp only [List.map_nil, List.foldl_nil, curAlg, curCst, ite_eq_left har]
    congr 2
    funext i
    exact absurd i.2 (by omega)
  · have hcst : ((curAlg A bot).cst s).1 = .pap s [] := by simp [curAlg, curCst, har]
    rw [hcst, List.map_ofFn,
      fold_pap A bot s hs _ [] (by simp) (by simp only [List.length_nil]; omega)]
    have hall : (List.ofFn (Subtype.val ∘ y)).all Cur.isVal = true ↔ ∀ i, (y i).1.isVal = true := by
      simp [List.all_eq_true, List.mem_ofFn]
    by_cases h : ∀ i, (y i).1.isVal = true
    · rw [ite_eq_left (hall.mpr h), ite_eq_left h]
      congr 2
      funext i
      simp only [List.nil_append, List.map_ofFn]
      exact getD_ofFn bot _ i
    · rw [ite_eq_right (fun h' => h (hall.mp h')), ite_eq_right h]

/-! ### Shape facts about the 38 rules, checked by evaluation -/

/-- The head of a pattern is a non-guard symbol. -/
def headPlain : PT → Bool
  | .var _ => false
  | .app s _ => !isGuard s

theorem check_heads : ∀ a : Fin 19,
    headPlain (gRule a).lhs = true ∧ headPlain (gRule a).rhs = true := by decide

theorem check_vars_same : ∀ a : Fin 19, a.val < 18 → ∀ x : Fin 8,
    ((gRule a).lhs.occ x ≠ 0 ↔ (gRule a).rhs.occ x ≠ 0) := by decide

theorem check_rule18 : (gRule 18).rhs = pacc := by
  have h18 : ¬ ((18 : Fin 19).val < 18) := by decide
  simp only [gRule, smallP, h18, dite_false, pacc, guardP]
  congr 1
  funext i
  exact i.elim0

/-! ### Values of patterns in the curried model -/

variable (hS : StrictModel A bot)

/-- If every variable of `p` takes a value, `p` evaluates as in the source model. -/
theorem evalP_good : ∀ (p : PT) (α : ℕ → CG D), (∀ x, p.occ x ≠ 0 → (α x).1.isVal = true) →
    ((curAlg A bot).src.evalP α p).1 = .val (A.evalP (fun x => (α x).1.get bot) p)
  | .var x, α, h => by
      have hx := h x (by simp [Pat.occ])
      simp only [Alg.evalP]
      cases hα : (α x).1 with
      | val d => simp [Cur.get]
      | pap _ _ => rw [hα] at hx; simp [Cur.isVal] at hx
  | .app s ps, α, h => by
      have ih : ∀ i, ((curAlg A bot).src.evalP α (ps i)).1 =
          .val (A.evalP (fun x => (α x).1.get bot) (ps i)) :=
        fun i => evalP_good (ps i) α (fun x hx => h x (occ_app_ne i hx))
      cases s with
      | f a =>
          simp only [Alg.evalP]
          rw [src_fn_f, ih]
          simp only [Cur.isVal, Cur.get, ↓reduceIte]
          congr 2
          funext i
          rw [Subsingleton.elim i 0]
      | g a =>
          simp only [Alg.evalP]
          rw [src_fn_g, ih]
          simp only [Cur.isVal, Cur.get, ↓reduceIte]
          congr 2
          funext i
          rw [Subsingleton.elim i 0]
      | _ =>
          simp only [Alg.evalP]
          rw [src_fn_plain A bot _ rfl, ite_eq_left (fun i => by rw [ih]; rfl)]
          congr 2
          funext i
          rw [ih]
          rfl

include hS in
/-- A variable bound to a partial application makes the pattern `⊥` or a partial application. -/
theorem evalP_junk : ∀ (p : PT) (α : ℕ → CG D) (x : ℕ), p.occ x ≠ 0 → (α x).1.isVal = false →
    ((curAlg A bot).src.evalP α p).1.isVal = false ∨ ((curAlg A bot).src.evalP α p).1 = .val bot
  | .var y, α, x, hocc, hj => by
      rw [occ_var_ne hocc]
      exact Or.inl hj
  | .app s ps, α, x, hocc, hj => by
      obtain ⟨i, hi⟩ := occ_app_exists hocc
      have ih := evalP_junk (ps i) α x hi hj
      cases s with
      | f a =>
          simp only [Alg.evalP]
          have : i = 0 := Subsingleton.elim _ _
          subst this
          rw [src_fn_f]
          rcases ih with h1 | h1
          · rw [h1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Or.inl h1
          · rw [h1]
            simp only [Cur.isVal, Cur.get, ↓reduceIte]
            exact Or.inr (congrArg Cur.val (hS.strict _ _ ⟨0, rfl⟩))
      | g a =>
          simp only [Alg.evalP]
          have : i = 0 := Subsingleton.elim _ _
          subst this
          rw [src_fn_g]
          rcases ih with h1 | h1
          · rw [h1]
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Or.inl h1
          · rw [h1]
            simp only [Cur.isVal, Cur.get, ↓reduceIte]
            exact Or.inr (congrArg Cur.val (hS.strict _ _ ⟨0, rfl⟩))
      | _ =>
          right
          simp only [Alg.evalP]
          rw [src_fn_plain A bot _ rfl]
          split_ifs with hall
          · congr 1
            apply hS.strict _ _
            refine ⟨i, ?_⟩
            rcases ih with h1 | h1
            · exact absurd (hall i) (by rw [h1]; simp)
            · simp only [h1, Cur.get]
          · rfl

theorem plain_isVal (s : MSym) (hs : isGuard s = false) (ps : Fin (MSym.ar s) → PT)
    (α : ℕ → CG D) : ((curAlg A bot).src.evalP α (Pat.app s ps)).1.isVal = true := by
  simp only [Alg.evalP]
  rw [src_fn_plain A bot s hs]
  split_ifs <;> rfl

include hS in
theorem plain_val_bot (p : PT) (hp : headPlain p = true) (α : ℕ → CG D) (x : ℕ)
    (hocc : p.occ x ≠ 0) (hj : (α x).1.isVal = false) :
    ((curAlg A bot).src.evalP α p).1 = .val bot := by
  cases p with
  | var n => simp [headPlain] at hp
  | app s ps =>
      have hs : isGuard s = false := by simpa [headPlain] using hp
      rcases evalP_junk A bot hS (.app s ps) α x hocc hj with h | h
      · rw [plain_isVal A bot s hs ps α] at h
        exact absurd h (by simp)
      · exact h

include hS in
/-- `g (f z) = z` in the curried model. -/
theorem curried_gf (a : Fin 19) (z : CG D) :
    (curAlg A bot).src.fn (.g a) (fun _ => (curAlg A bot).src.fn (.f a) (fun _ => z)) = z := by
  apply Subtype.ext
  simp only [src_fn_g, src_fn_f]
  obtain ⟨z, hz⟩ := z
  cases z with
  | val d =>
      have hmem : fRule a ∈ RS :=
        List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))
      have h := hS.models (fRule a) hmem (fun _ => d)
      simp only [fRule, Alg.evalP, V, Matrix.cons_val_fin_one] at h
      simp [Cur.isVal, Cur.get, h]
  | pap s l => simp [Cur.isVal]

include hS in
/-- The curried model satisfies the 38 rules. -/
theorem models_curried : Models RS (curAlg A bot).src := by
  intro ρ hρ α
  rcases List.mem_append.mp hρ with h | h <;> obtain ⟨a, -, rfl⟩ := List.mem_map.mp h
  · -- a guarded machine identity
    apply Subtype.ext
    by_cases hgood : ∀ x, ((gRule a).lhs.occ x ≠ 0 ∨ (gRule a).rhs.occ x ≠ 0) →
        (α x).1.isVal = true
    · rw [evalP_good A bot _ α (fun x hx => hgood x (Or.inl hx)),
        evalP_good A bot _ α (fun x hx => hgood x (Or.inr hx))]
      congr 1
      exact hS.models _ hρ _
    · push Not at hgood
      obtain ⟨x, hocc, hj⟩ := hgood
      have hj' : (α x).1.isVal = false := by simpa using hj
      have hx8 : x < 8 := by
        by_contra hx
        push Not at hx
        rcases hocc with h1 | h1
        · exact h1 (occ_eq_zero_of_varsLt 8 _ (check_vars a).1 x hx)
        · exact h1 (occ_eq_zero_of_varsLt 8 _ (check_vars a).2 x hx)
      by_cases ha : a.val < 18
      · have hiff := check_vars_same a ha ⟨x, hx8⟩
        have hl : (gRule a).lhs.occ x ≠ 0 := by rcases hocc with h1 | h1; exacts [h1, hiff.mpr h1]
        have hr : (gRule a).rhs.occ x ≠ 0 := hiff.mp hl
        rw [plain_val_bot A bot hS _ (check_heads a).1 α x hl hj',
          plain_val_bot A bot hS _ (check_heads a).2 α x hr hj']
      · have ha18 : a = 18 := by
          have h18 : ((18 : Fin 19) : ℕ) = 18 := rfl
          have := a.isLt
          exact Fin.ext (by omega)
        subst ha18
        have hl : (gRule 18).lhs.occ x ≠ 0 := by
          rcases hocc with h1 | h1
          · exact h1
          · rw [check_rule18] at h1; simp [pacc, Pat.occ] at h1
        rw [plain_val_bot A bot hS _ (check_heads 18).1 α x hl hj', check_rule18]
        simp only [pacc, Alg.evalP]
        rw [src_fn_plain A bot .acc rfl, ite_eq_left (fun i => absurd i.2 (by simp [MSym.ar]))]
        rw [← hS.acc]
        congr 2
        funext i
        exact absurd i.2 (by simp [MSym.ar])
  · -- a guard-removal rule `g (f x) = x`
    simp only [fRule, Alg.evalP, V, Matrix.cons_val_fin_one]
    exact curried_gf A bot hS a (α 0)

/-- Ground terms evaluate as in the source model. -/
theorem evalG_curried : ∀ t : T, ((curAlg A bot).src.evalG t).1 = .val (A.evalG t)
  | .app s args => by
      have ih : ∀ i, ((curAlg A bot).src.evalG (args i)).1 = .val (A.evalG (args i)) :=
        fun i => evalG_curried (args i)
      cases s with
      | f a =>
          simp only [Alg.evalG]
          rw [src_fn_f, ih]
          simp only [Cur.isVal, Cur.get, ↓reduceIte]
          congr 2
          funext i
          rw [Subsingleton.elim i 0]
      | g a =>
          simp only [Alg.evalG]
          rw [src_fn_g, ih]
          simp only [Cur.isVal, Cur.get, ↓reduceIte]
          congr 2
          funext i
          rw [Subsingleton.elim i 0]
      | _ =>
          simp only [Alg.evalG]
          rw [src_fn_plain A bot _ rfl, ite_eq_left (fun i => by rw [ih]; rfl)]
          congr 2
          funext i
          rw [ih]
          rfl

include hS in
theorem curried_models : BModels (curAlg A bot) := by
  intro r hr α
  obtain ⟨ρ, hρ, rfl⟩ := List.mem_map.mp hr
  simp only
  rw [BAlg.evP_encP, BAlg.evP_encP]
  exact models_curried A bot hS ρ hρ α

/-- Separation transfers to the curried model. -/
theorem curried_sep {t u : T} (hne : A.evalG t ≠ A.evalG u) :
    (curAlg A bot).ev (enc t) ≠ (curAlg A bot).ev (enc u) := by
  rw [BAlg.ev_enc, BAlg.ev_enc]
  intro h
  apply hne
  have h1 := congrArg Subtype.val h
  rw [evalG_curried A bot, evalG_curried A bot] at h1
  exact Cur.val.inj h1

omit A bot in
/-- The carrier is finite when the source carrier is. -/
def cgCode : CG D → Option D × MSym × (Fin 9 → Option D)
  | ⟨.val d, _⟩ => (some d, .z, fun _ => none)
  | ⟨.pap s l, _⟩ => (none, s, fun i => l[i.val]?)

omit A bot in
theorem cgCode_injective : Function.Injective (cgCode (D := D)) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h
  cases x with
  | val d =>
      cases y with
      | val d' => simp [cgCode] at h; subst h; rfl
      | pap _ _ => simp [cgCode] at h
  | pap s l =>
      cases y with
      | val _ => simp [cgCode] at h
      | pap s' l' =>
          simp only [cgCode, Prod.mk.injEq, true_and] at h
          obtain ⟨rfl, hl⟩ := h
          have hlen : l.length < 9 := lt_of_lt_of_le hx (by have := ar_le s; omega)
          have hlen' : l'.length < 9 := lt_of_lt_of_le hy (by have := ar_le s; omega)
          have : l = l' := by
            apply List.ext_getElem?
            intro n
            by_cases hn : n < 9
            · exact congrFun hl ⟨n, hn⟩
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          subst this
          rfl

omit A bot in
instance [Finite D] : Finite (CG D) := Finite.of_injective _ cgCode_injective

include hS in
/-- Transfer. A strict finite model of `RS` that separates `t` and `u` gives a finite model
of the 38 identities that separates their encodings. -/
theorem curried_finSepB [Finite D] {t u : T} (hne : A.evalG t ≠ A.evalG u) :
    FinSepB (enc t) (enc u) :=
  ⟨CG D, inferInstance, curAlg A bot, curried_models A bot hS, curried_sep A bot hne⟩

end Model

/-! ## 5. The two cases, and undecidability -/

theorem finSepB_of_reject {e : ℕ} (h : 1 ∈ U e) :
    FinSepB (enc (inputT (enCode cU) e)) (enc accT) := by
  obtain ⟨D, hD, A, bot, hS, -, hne⟩ := strict_finite_of_reject h
  exact curried_finSepB A bot hS hne

theorem not_finSepB_of_accept {e : ℕ} (h : 0 ∈ U e) :
    ¬ FinSepB (enc (inputT (enCode cU) e)) (enc accT) :=
  not_finSepB_of_not_finSep (not_finSep_of_accept h)

theorem finSepB_not_computable :
    ¬ ComputablePred (fun e => FinSepB (enc (inputT (enCode cU) e)) (enc accT)) := by
  intro hc
  exact U_inseparable ⟨fun e => ¬ FinSepB (enc (inputT (enCode cU) e)) (enc accT), hc.not,
    fun e h => not_finSepB_of_accept h, fun e h hn => hn (finSepB_of_reject h)⟩

/-- For every `e`, some model of the 38 identities separates the encoded input from `acc`: the
normal-form model, curried. It is infinite. -/
theorem enc_separated (e : ℕ) : ∃ (D : Type) (I : BAlg D), BModels I ∧
    I.ev (enc (inputT (enCode cU) e)) ≠ I.ev (enc accT) := by
  obtain ⟨D, A, bot, hS, hsep⟩ := strict_separating_model
  exact ⟨CG D, curAlg A bot, curried_models A bot hS, curried_sep A bot (hsep e)⟩

/-! ## 6. The inputs are distinct normal forms of the 38 identities read as rewrite rules -/

def BP.subst (θ : ℕ → BT) : BP → BT
  | .var n => θ n
  | .k s => .k s
  | .ap a b => .ap (a.subst θ) (b.subst θ)

/-- One-hole contexts of binary terms. -/
inductive BCtx : Type
  | hole : BCtx
  | apL (c : BCtx) (b : BT) : BCtx
  | apR (a : BT) (c : BCtx) : BCtx

def BCtx.fill : BCtx → BT → BT
  | .hole, t => t
  | .apL c b, t => .ap (c.fill t) b
  | .apR a c, t => .ap a (c.fill t)

/-- One rewrite step with the 38 identities oriented left to right. -/
def BStep (t t' : BT) : Prop :=
  ∃ (K : BCtx), ∃ r ∈ BS, ∃ θ : ℕ → BT, t = K.fill (r.1.subst θ) ∧ t' = K.fill (r.2.subst θ)

def BNF (t : BT) : Prop := ∀ t', ¬ BStep t t'

/-- Does a term contain a guard constant? -/
def BT.hasG : BT → Bool
  | .k s => isGuard s
  | .ap a b => a.hasG || b.hasG

def BP.hasG : BP → Bool
  | .var _ => false
  | .k s => isGuard s
  | .ap a b => a.hasG || b.hasG

theorem subst_hasG (θ : ℕ → BT) : ∀ p : BP, p.hasG = true → (p.subst θ).hasG = true
  | .var _, h => by simp [BP.hasG] at h
  | .k s, h => by simpa [BP.subst, BT.hasG, BP.hasG] using h
  | .ap a b, h => by
      simp only [BP.hasG, Bool.or_eq_true] at h
      simp only [BP.subst, BT.hasG, Bool.or_eq_true]
      rcases h with h | h
      · exact Or.inl (subst_hasG θ a h)
      · exact Or.inr (subst_hasG θ b h)

theorem fill_hasG (t : BT) (ht : t.hasG = true) : ∀ K : BCtx, (K.fill t).hasG = true
  | .hole => ht
  | .apL c b => by simp [BCtx.fill, BT.hasG, fill_hasG t ht c]
  | .apR a c => by simp [BCtx.fill, BT.hasG, fill_hasG t ht c]

/-- Every left side contains a guard constant. -/
theorem check_lhs_hasG : BS.all (fun r => r.1.hasG) = true := by decide

theorem lhs_hasG : ∀ r ∈ BS, r.1.hasG = true := by
  have := check_lhs_hasG
  rw [List.all_eq_true] at this
  exact this

/-- A term without guard constants is a normal form. -/
theorem nf_of_noG (t : BT) (h : t.hasG = false) : BNF t := by
  rintro t' ⟨K, r, hr, θ, rfl, -⟩
  have := fill_hasG _ (subst_hasG θ _ (lhs_hasG r hr)) K
  rw [h] at this
  exact Bool.false_ne_true this

theorem foldl_hasG (h : BT) (l : List BT) :
    (l.foldl BT.ap h).hasG = (h.hasG || l.any BT.hasG) := by
  induction l generalizing h with
  | nil => simp
  | cons a l ih => simp [List.foldl_cons, ih, BT.hasG, Bool.or_assoc]

theorem enc_noG : ∀ t : T, ¬ t.hasGuard → (enc t).hasG = false
  | .app s args, h => by
      simp only [GT.hasGuard, not_or, not_exists] at h
      obtain ⟨hs, hargs⟩ := h
      rw [enc, foldl_hasG]
      simp only [BT.hasG, Bool.or_eq_false_iff, List.any_eq_false, List.mem_ofFn]
      refine ⟨by simpa using hs, ?_⟩
      rintro _ ⟨i, rfl⟩
      simp [enc_noG (args i) (hargs i)]

theorem inputT_noGuard (C : T) (hC : dataG C = true) (e : ℕ) : ¬ (inputT C e).hasGuard := by
  simp only [inputT, GT.hasGuard, not_or, not_exists]
  refine ⟨by simp [isGuard], fun i => ?_⟩
  fin_cases i
  exacts [noGuard_of_data _ hC, noGuard_of_data _ (dataG_enCont .halt),
    noGuard_of_data _ (dataG_enList [e]), noGuard_of_data _ dataG_hnilT]

theorem enc_input_ne_acc (C : T) (e : ℕ) : enc (inputT C e) ≠ enc accT := by
  simp [enc, inputT, accT, List.ofFn_succ]

/-! ### Soundness of rewriting, and non-equivalence -/

theorem ev_subst {D : Type} (I : BAlg D) (θ : ℕ → BT) :
    ∀ p : BP, I.ev (p.subst θ) = I.evP (fun x => I.ev (θ x)) p
  | .var _ => rfl
  | .k _ => rfl
  | .ap a b => by simp only [BP.subst, BAlg.ev, BAlg.evP, ev_subst I θ a, ev_subst I θ b]

theorem ev_fill {D : Type} (I : BAlg D) {u v : BT} (h : I.ev u = I.ev v) :
    ∀ K : BCtx, I.ev (K.fill u) = I.ev (K.fill v)
  | .hole => h
  | .apL c _ => by simp only [BCtx.fill, BAlg.ev, ev_fill I h c]
  | .apR _ c => by simp only [BCtx.fill, BAlg.ev, ev_fill I h c]

/-- Models identify the two sides of every step, hence every pair of equivalent terms. -/
theorem sound_eqv {D : Type} (I : BAlg D) (hI : BModels I) {t t' : BT}
    (h : EqvGen BStep t t') : I.ev t = I.ev t' := by
  induction h with
  | rel _ _ h =>
      obtain ⟨K, r, hr, θ, rfl, rfl⟩ := h
      apply ev_fill I
      rw [ev_subst, ev_subst]
      exact hI r hr _
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

theorem enc_not_eqv (e : ℕ) : ¬ EqvGen BStep (enc (inputT (enCode cU) e)) (enc accT) := by
  obtain ⟨D, I, hI, hne⟩ := enc_separated e
  exact fun h => hne (sound_eqv I hI h)

/-- The 38 identities
`BS` in one binary operation and constants form a fixed system. For a fixed ground term `C` and
every `e`, the encoded input and `acc` are distinct normal forms of `BS`, not equivalent under `BS`;
whether some finite model of `BS` separates them is not computable in `e`. -/
theorem curried_fixed_system :
    BS.length = 38 ∧
    ∃ C : T,
      (∀ e, BNF (enc (inputT C e)) ∧ BNF (enc accT) ∧ enc (inputT C e) ≠ enc accT ∧
        ¬ EqvGen BStep (enc (inputT C e)) (enc accT)) ∧
      ¬ ComputablePred (fun e => FinSepB (enc (inputT C e)) (enc accT)) := by
  refine ⟨BS_length, enCode cU,
    fun e => ⟨?_, ?_, enc_input_ne_acc _ e, enc_not_eqv e⟩, finSepB_not_computable⟩
  · exact nf_of_noG _ (enc_noG _ (inputT_noGuard _ (dataG_enCode cU) e))
  · exact nf_of_noG _ (by simp [enc, accT, BT.hasG, isGuard])

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryWithConstants
