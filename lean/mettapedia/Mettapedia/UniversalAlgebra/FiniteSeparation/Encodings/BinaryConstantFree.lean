module

public import Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryWithConstants
public import Mettapedia.UniversalAlgebra.FiniteSeparation.Magma.Terms

/-!
# The machine rules in one binary operation without constants

A magma term has variables and one binary operation, and nothing else. Starting from the
curried system of `Encodings.BinaryWithConstants`, every constant `k s` becomes a *tag*: a fixed term in one
variable `x₀`,

    tag s = comb (code s + 1) x₀ ⋆ (x₀ ⋆ x₀),   comb 0 x = x ⋆ x,   comb (n+1) x = comb n x ⋆ x,

and pattern variable `n` becomes `x (n+1)`. The identities `E` are the translations of the
19 *unguarded* identities: the 18 machine identities and the halting identity. The queries
are the translated input term and `acc`, both terms in the single variable `x₀`.

* **Accepting case.** A finite magma satisfying `E` and a value `a` of `x₀` give a finite model
  of `RS`: guards act as identities, every other symbol applies its tag (evaluated at `a`) to
  its arguments. A finite model of `RS` cannot separate the two terms.
* **Rejecting case.** The finite curried model of the rejecting run is extended by a base
  point `c` and a chain `σ₀ … σ₇₉` with `c ⋆ c = σ₀`, `σₙ ⋆ c = σₙ₊₁`, and
  `σₙ ⋆ σ₀ = tag value of the symbol with code n - 1`. At `x₀ = c` every tag evaluates to its
  constant and the identities hold as in that system. At every other base every tag evaluates to
  `⊥ = val bot`, which absorbs from the left, and every side of every identity starts with
  a tag.

The guards are dropped, and with them the separation by an infinite model: when the
machine accepts, the input and `acc` are equal in *every* model of `E`, not only the finite
ones. With guards, a constant-free encoding of this kind fails at every idempotent base `u`:
every one-variable term takes the value `u` there, all tags coincide, and `g (f x) = x` would
force left multiplication by `u` to be an involution. `SingleLaw.Undecidable` solves this in another way.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree

open Magma FixedRewriteSystem Relation Turing.ToPartrec Encodings.BinaryWithConstants

/-! ## 1. Tags -/

/-- An injective code of the source symbols, below 76. -/
def code : MSym → ℕ
  | .z => 0 | .suc => 1 | .nil => 2 | .cons => 3 | .zero' => 4 | .succ => 5 | .tail => 6
  | .ccons => 7 | .ccomp => 8 | .ccase => 9 | .cfix => 10 | .khalt => 11 | .kcons1 => 12
  | .kcons2 => 13 | .kcomp => 14 | .kfix => 15 | .N => 16 | .R => 17 | .hnil => 18 | .acc => 19
  | .h ρ => 20 + ρ.val | .f ρ => 38 + ρ.val | .g ρ => 57 + ρ.val

theorem code_lt (s : MSym) : code s < 76 := by
  cases s <;> simp only [code] <;> omega

def decode (n : ℕ) : Option MSym :=
  if h : n < 20 then some (plainSyms ⟨n, h⟩)
  else if h2 : n < 38 then some (.h ⟨n - 20, by omega⟩)
  else if h3 : n < 57 then some (.f ⟨n - 38, by omega⟩)
  else if h4 : n < 76 then some (.g ⟨n - 57, by omega⟩)
  else none

theorem decode_code (s : MSym) : decode (code s) = some s := by
  cases s with
  | h ρ =>
      have := ρ.isLt
      show decode (20 + ρ.val) = _
      unfold decode
      rw [dite_eq_right (by omega), dite_eq_left (by omega)]
      simp
  | f ρ =>
      have := ρ.isLt
      show decode (38 + ρ.val) = _
      unfold decode
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]
      simp
  | g ρ =>
      have := ρ.isLt
      show decode (57 + ρ.val) = _
      unfold decode
      rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_left (by omega)]
      simp
  | _ => rfl

/-- `comb 0 x = x ⋆ x`, `comb (n+1) x = comb n x ⋆ x`. -/
def comb : ℕ → MagmaTerm → MagmaTerm
  | 0, x => .ap x x
  | n + 1, x => .ap (comb n x) x

/-- The tag of `s`: a term in the variable `0` alone. -/
def tag (s : MSym) : MagmaTerm := .ap (comb (code s + 1) (.var 0)) (.ap (.var 0) (.var 0))

theorem comb_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    ∀ n, (comb n (.var 0)).eval op γ = (comb n (.var 0)).eval op γ'
  | 0 => by simp [comb, MagmaTerm.eval, h]
  | n + 1 => by simp [comb, MagmaTerm.eval, h, comb_eval_congr op h n]

theorem tag_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0)
    (s : MSym) : (tag s).eval op γ = (tag s).eval op γ' := by
  simp [tag, MagmaTerm.eval, h, comb_eval_congr op h]

theorem comb_occurs (n : ℕ) (hn : n ≠ 0) : ∀ m, (comb m (.var 0)).occurs n = false
  | 0 => by simp [comb, MagmaTerm.occurs, Ne.symm hn]
  | m + 1 => by simp [comb, MagmaTerm.occurs, comb_occurs n hn m, Ne.symm hn]

theorem tag_occurs (s : MSym) (n : ℕ) (hn : n ≠ 0) : (tag s).occurs n = false := by
  simp [tag, MagmaTerm.occurs, comb_occurs n hn, Ne.symm hn]

/-! ## 2. The translation, the identities and the queries -/

/-- Constants become tags; pattern variable `n` becomes `n + 1`. -/
def tr : BP → MagmaTerm
  | .var n => .var (n + 1)
  | .k s => tag s
  | .ap a b => .ap (tr a) (tr b)

def trG : BT → MagmaTerm
  | .k s => tag s
  | .ap a b => .ap (trG a) (trG b)

theorem tr_foldl (h : BP) (l : List BP) : tr (l.foldl BP.ap h) = (l.map tr).foldl MagmaTerm.ap (tr h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, tr]

theorem trG_foldl (h : BT) (l : List BT) :
    trG (l.foldl BT.ap h) = (l.map trG).foldl MagmaTerm.ap (trG h) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, trG]

/-- The 19 constant-free identities: the unguarded machine identities and the halting
identity, curried and with tags for constants. -/
def E : List (MagmaTerm × MagmaTerm) :=
  (List.finRange 19).map fun a => (tr (encP (bigP a)), tr (encP (smallP a)))

theorem E_length : E.length = 19 := by simp [E]

/-- The two queries, terms in the variable `0` alone. -/
noncomputable def qIn (e : ℕ) : MagmaTerm := trG (enc (inputT (enCode cU) e))

def qAcc : MagmaTerm := trG (enc accT)

theorem trG_occurs (n : ℕ) (hn : n ≠ 0) : ∀ t : BT, (trG t).occurs n = false
  | .k s => tag_occurs s n hn
  | .ap a b => by simp [trG, MagmaTerm.occurs, trG_occurs n hn a, trG_occurs n hn b]

theorem trG_eval_congr {M : Type} (op : M → M → M) {γ γ' : ℕ → M} (h : γ 0 = γ' 0) :
    ∀ t : BT, (trG t).eval op γ = (trG t).eval op γ'
  | .k s => tag_eval_congr op h s
  | .ap a b => by simp only [trG, MagmaTerm.eval, trG_eval_congr op h a, trG_eval_congr op h b]

/-- Pattern variables are below `m`. -/
def pVarsLt (m : ℕ) : BP → Bool
  | .var n => decide (n < m)
  | .k _ => true
  | .ap a b => pVarsLt m a && pVarsLt m b

theorem tr_occurs_ge (n : ℕ) (hn : 9 ≤ n) : ∀ p : BP, pVarsLt 8 p = true → (tr p).occurs n = false
  | .var m, h => by
      simp only [pVarsLt, decide_eq_true_eq] at h
      simp only [tr, MagmaTerm.occurs, beq_eq_false_iff_ne, ne_eq]
      omega
  | .k s, _ => tag_occurs s n (by omega)
  | .ap a b, h => by
      simp only [pVarsLt, Bool.and_eq_true] at h
      simp [tr, MagmaTerm.occurs, tr_occurs_ge n hn a h.1, tr_occurs_ge n hn b h.2]

/-! ### Shape facts about the 19 curried patterns, checked by evaluation -/

def pIsVar : BP → Bool
  | .var _ => true
  | _ => false

/-- Well-formed curried patterns: no guard constant, no variable in function position. -/
def pwf : BP → Bool
  | .var _ => true
  | .k s => !isGuard s
  | .ap a b => !pIsVar a && pwf a && pwf b

/-- The leftmost leaf is a constant. -/
def pHeadK : BP → Bool
  | .var _ => false
  | .k _ => true
  | .ap a _ => pHeadK a

theorem check_shapes : ∀ a : Fin 19,
    pwf (encP (bigP a)) = true ∧ pwf (encP (smallP a)) = true ∧
    pIsVar (encP (bigP a)) = false ∧ pIsVar (encP (smallP a)) = false ∧
    pHeadK (encP (bigP a)) = true ∧ pHeadK (encP (smallP a)) = true ∧
    pVarsLt 8 (encP (bigP a)) = true ∧ pVarsLt 8 (encP (smallP a)) = true ∧
    (bigP a).hasGuardB = false ∧ (smallP a).hasGuardB = false := by decide

/-! ## 3. Accepting case: a finite magma gives a finite model of `RS` -/

theorem guard_pos {s : MSym} (hs : isGuard s = true) : 0 < MSym.ar s := by
  cases s <;> simp_all [isGuard, MSym.ar]

/-- With identity guards, guarding a pattern does not change its value. -/
theorem evalP_guardP {D : Type} (I : Alg msig D)
    (hf : ∀ (ρ : Fin 19) (args : Fin 1 → D), I.fn (.f ρ) args = args 0) (ρ : Fin 19)
    (β : ℕ → D) : ∀ p : PT, I.evalP β (guardP ρ p) = I.evalP β p
  | .var x => by simp [guardP, Alg.evalP, hf]
  | .app s ps => by
      simp only [guardP, Alg.evalP]
      congr 1
      funext i
      exact evalP_guardP I hf ρ β (ps i)

section Accept

variable {M : Type} (op : M → M → M) (a : M)

/-- The source algebra of a magma at base `a`: guards are identities; any other symbol
applies its tag, evaluated at `a`, to its arguments. -/
def srcM : Alg msig M where
  fn s args := if hs : isGuard s = true then args ⟨0, guard_pos hs⟩
    else (List.ofFn args).foldl op ((tag s).eval op fun _ => a)

theorem srcM_f (ρ : Fin 19) (args : Fin 1 → M) : (srcM op a).fn (.f ρ) args = args 0 := rfl

theorem srcM_g (ρ : Fin 19) (args : Fin 1 → M) : (srcM op a).fn (.g ρ) args = args 0 := rfl

/-- Variable `0` is the base point, variable `n + 1` is pattern variable `n`. -/
def shiftA (β : ℕ → M) : ℕ → M
  | 0 => a
  | n + 1 => β n

theorem tr_eval (β : ℕ → M) : ∀ p : PT, p.hasGuardB = false →
    (tr (encP p)).eval op (shiftA a β) = (srcM op a).evalP β p
  | .var n, _ => rfl
  | .app s ps, h => by
      simp only [Pat.hasGuardB, Bool.or_eq_false_iff, List.any_eq_false, List.mem_ofFn,
        forall_exists_index, forall_apply_eq_imp_iff, id_eq, Bool.not_eq_true] at h
      obtain ⟨hs, hps⟩ := h
      have ih : ∀ i, (tr (encP (ps i))).eval op (shiftA a β) = (srcM op a).evalP β (ps i) :=
        fun i => tr_eval β (ps i) (hps i)
      rw [encP, tr_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [Alg.evalP, srcM, hs, Bool.false_eq_true, dite_false, tr]
      rw [tag_eval_congr op (γ' := fun _ => a) rfl]
      congr 1
      exact congrArg List.ofFn (funext fun i => ih i)

theorem trG_eval : ∀ t : T, ¬ t.hasGuard →
    (trG (enc t)).eval op (fun _ => a) = (srcM op a).evalG t
  | .app s args, h => by
      simp only [GT.hasGuard, not_or, not_exists] at h
      obtain ⟨hs, hargs⟩ := h
      have hs' : isGuard s = false := by simpa using hs
      have ih : ∀ i, (trG (enc (args i))).eval op (fun _ => a) = (srcM op a).evalG (args i) :=
        fun i => trG_eval (args i) (hargs i)
      rw [enc, trG_foldl, eval_foldl, List.map_map, List.map_ofFn]
      simp only [Alg.evalG, srcM, hs', Bool.false_eq_true, dite_false, trG]
      congr 1
      exact congrArg List.ofFn (funext fun i => ih i)

theorem srcM_models (hE : MModels op E) : Models RS (srcM op a) := by
  intro ρ hρ β
  rcases List.mem_append.mp hρ with h | h <;> obtain ⟨b, -, rfl⟩ := List.mem_map.mp h
  · show (srcM op a).evalP β (guardP b (bigP b)) = (srcM op a).evalP β (guardP b (smallP b))
    obtain ⟨-, -, -, -, -, -, -, -, hgb, hgs⟩ := check_shapes b
    rw [evalP_guardP _ (srcM_f op a) b β, evalP_guardP _ (srcM_f op a) b β,
      ← tr_eval op a β _ hgb, ← tr_eval op a β _ hgs]
    exact hE _ (List.mem_map.mpr ⟨b, List.mem_finRange b, rfl⟩) _
  · simp [fRule, Alg.evalP, V, srcM_f, srcM_g]

/-- A finite magma separating the translated terms gives a finite model of `RS` separating
the source terms. -/
theorem finSep_of_finSepM {t u : T} (ht : ¬ t.hasGuard) (hu : ¬ u.hasGuard)
    (h : FinSepM E (trG (enc t)) (trG (enc u))) : FinSep RS t u := by
  obtain ⟨M, hM, op, hE, γ, hne⟩ := h
  refine ⟨M, hM, srcM op (γ 0), srcM_models op (γ 0) hE, ?_⟩
  rw [← trG_eval op _ t ht, ← trG_eval op _ u hu]
  rwa [trG_eval_congr op (γ := fun _ => γ 0) (γ' := γ) rfl,
    trG_eval_congr op (γ := fun _ => γ 0) (γ' := γ) rfl]

end Accept

/-! ## 4. Rejecting case: the curried model with a base point and a chain -/

/-- Elements: the curried model, a base point `c`, and the chain `σ₀ … σ₇₉`. -/
inductive ME (D : Type) : Type
  | cg (x : CG D) : ME D
  | c : ME D
  | sig (n : Fin 80) : ME D

section Reject

variable {D : Type} (A : Alg msig D) (bot : D)

def vbot : CG D := ⟨.val bot, trivial⟩

def isGuardPap : Cur D → Bool
  | .pap s _ => isGuard s
  | .val _ => false

omit A bot in

def junkPap : CG D := ⟨.pap .suc [], by simp [Cur.ok, MSym.ar]⟩

omit A bot in

/-- What an element looks like to the curried model: new elements are junk. -/
def proj : ME D → CG D
  | .cg x => x
  | .c => junkPap
  | .sig _ => junkPap

/-- The operation. Curried elements other than guard tags act as in the curried model; the
chain computes the tags at `c`; everything else gives `⊥`. -/
def meOp : ME D → ME D → ME D
  | .cg x, .cg y => .cg (if isGuardPap x.1 then vbot bot else (curAlg A bot).op x y)
  | .cg _, .c => .cg (vbot bot)
  | .cg _, .sig _ => .cg (vbot bot)
  | .c, .c => .sig 0
  | .c, .cg _ => .cg (vbot bot)
  | .c, .sig _ => .cg (vbot bot)
  | .sig n, .c => if h : n.val + 1 < 80 then .sig ⟨n.val + 1, h⟩ else .cg (vbot bot)
  | .sig n, .sig m =>
      if m.val = 0 ∧ 1 ≤ n.val then
        match decode (n.val - 1) with
        | some s => .cg ((curAlg A bot).cst s)
        | none => .cg (vbot bot)
      else .cg (vbot bot)
  | .sig _, .cg _ => .cg (vbot bot)

omit A bot in

def meCode : ME D → Option (CG D) × Fin 81
  | .cg x => (some x, 0)
  | .c => (none, 0)
  | .sig n => (none, n.succ)

omit A bot in

theorem meCode_injective : Function.Injective (meCode (D := D)) := by
  intro x y h
  cases x <;> cases y <;> simp_all [meCode, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

omit A bot in

instance [Finite D] : Finite (ME D) := Finite.of_injective _ meCode_injective

/-! ### At the base point `c` every tag is its constant -/

theorem comb_at_c (γ : ℕ → ME D) (hc : γ 0 = .c) :
    ∀ n (hn : n < 80), (comb n (.var 0)).eval (meOp A bot) γ = .sig ⟨n, hn⟩
  | 0, _ => by simp [comb, MagmaTerm.eval, hc, meOp]
  | n + 1, hn => by
      simp only [comb, MagmaTerm.eval]
      rw [comb_at_c γ hc n (by omega), hc]
      simp [meOp, hn]

theorem tag_at_c (γ : ℕ → ME D) (hc : γ 0 = .c) (s : MSym) :
    (tag s).eval (meOp A bot) γ = .cg ((curAlg A bot).cst s) := by
  have hs := code_lt s
  simp only [tag, MagmaTerm.eval]
  rw [comb_at_c A bot γ hc (code s + 1) (by omega), hc]
  simp [meOp, decode_code]

/-! ### At any other base every tag is `⊥` -/

theorem vbot_left (z : ME D) : meOp A bot (.cg (vbot bot)) z = .cg (vbot bot) := by
  cases z <;> simp [meOp, vbot, isGuardPap, curAlg, curOp]

theorem self_ne_c (b : ME D) (hb : b ≠ .c) : meOp A bot b b = .cg (vbot bot) := by
  cases b with
  | cg x =>
      obtain ⟨x, hx⟩ := x
      cases x with
      | val d => simp [meOp, isGuardPap, curAlg, curOp, vbot]
      | pap s l =>
          by_cases hs : isGuard s = true
          · simp [meOp, isGuardPap, hs]
          · simp [meOp, isGuardPap, hs, curAlg, curOp, vbot]
  | c => exact absurd rfl hb
  | sig n =>
      simp only [meOp]
      rw [ite_eq_right (by omega)]

theorem comb_at_junk (γ : ℕ → ME D) (hb : γ 0 ≠ .c) :
    ∀ n, (comb n (.var 0)).eval (meOp A bot) γ = .cg (vbot bot)
  | 0 => by simp only [comb, MagmaTerm.eval]; exact self_ne_c A bot _ hb
  | n + 1 => by
      simp only [comb, MagmaTerm.eval]
      rw [comb_at_junk γ hb n]
      exact vbot_left A bot _

theorem tag_at_junk (γ : ℕ → ME D) (hb : γ 0 ≠ .c) (s : MSym) :
    (tag s).eval (meOp A bot) γ = .cg (vbot bot) := by
  simp only [tag, MagmaTerm.eval]
  rw [comb_at_junk A bot γ hb]
  exact vbot_left A bot _

theorem eval_junk_base (γ : ℕ → ME D) (hb : γ 0 ≠ .c) :
    ∀ p : BP, pHeadK p = true → (tr p).eval (meOp A bot) γ = .cg (vbot bot)
  | .var _, h => by simp [pHeadK] at h
  | .k s, _ => tag_at_junk A bot γ hb s
  | .ap a b, h => by
      simp only [tr, MagmaTerm.eval]
      rw [eval_junk_base γ hb a h]
      exact vbot_left A bot _

/-! ### At `c` the magma computes the curried model -/

theorem meOp_cg (x : CG D) (hx : isGuardPap x.1 = false) (z : ME D) :
    meOp A bot (.cg x) z = .cg ((curAlg A bot).op x (proj z)) := by
  cases z with
  | cg y => simp [meOp, hx, proj]
  | c =>
      obtain ⟨x, hx'⟩ := x
      cases x with
      | val d => simp [meOp, proj, junkPap, curAlg, curOp, vbot]
      | pap s l =>
          have hs : isGuard s = false := by simpa [isGuardPap] using hx
          simp [meOp, proj, junkPap, curAlg, curOp, vbot, hs]
  | sig n =>
      obtain ⟨x, hx'⟩ := x
      cases x with
      | val d => simp [meOp, proj, junkPap, curAlg, curOp, vbot]
      | pap s l =>
          have hs : isGuard s = false := by simpa [isGuardPap] using hx
          simp [meOp, proj, junkPap, curAlg, curOp, vbot, hs]

theorem op_nonguard (x y : CG D) (hx : isGuardPap x.1 = false) :
    isGuardPap ((curAlg A bot).op x y).1 = false := by
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  cases x with
  | val d => simp [curAlg, curOp, isGuardPap]
  | pap s l =>
      have hs : isGuard s = false := by simpa [isGuardPap] using hx
      cases y with
      | val d =>
          simp only [curAlg, curOp]
          split_ifs <;> simp [isGuardPap, hs]
      | pap s' l' => simp [curAlg, curOp, isGuardPap, hs]

theorem cst_nonguard (s : MSym) (hs : isGuard s = false) :
    isGuardPap ((curAlg A bot).cst s).1 = false := by
  simp only [curAlg, curCst]
  split_ifs <;> simp [isGuardPap, hs]

theorem eval_at_c (γ : ℕ → ME D) (hc : γ 0 = .c) : ∀ p : BP, pwf p = true → pIsVar p = false →
    (tr p).eval (meOp A bot) γ = .cg ((curAlg A bot).evP (fun n => proj (γ (n + 1))) p) ∧
    isGuardPap ((curAlg A bot).evP (fun n => proj (γ (n + 1))) p).1 = false
  | .var _, _, h => by simp [pIsVar] at h
  | .k s, hw, _ => by
      have hs : isGuard s = false := by simpa [pwf] using hw
      exact ⟨tag_at_c A bot γ hc s, cst_nonguard A bot s hs⟩
  | .ap a b, hw, _ => by
      simp only [pwf, Bool.and_eq_true, Bool.not_eq_true'] at hw
      obtain ⟨⟨ha_var, ha⟩, hb⟩ := hw
      obtain ⟨iha, iga⟩ := eval_at_c γ hc a ha ha_var
      have ihb := fun (h : pIsVar b = false) => eval_at_c γ hc b hb h
      have hbproj : proj ((tr b).eval (meOp A bot) γ) =
          (curAlg A bot).evP (fun n => proj (γ (n + 1))) b := by
        cases hv : pIsVar b
        · rw [(ihb hv).1]; rfl
        · cases b with
          | var n => rfl
          | k _ => simp [pIsVar] at hv
          | ap _ _ => simp [pIsVar] at hv
      simp only [tr, MagmaTerm.eval, BAlg.evP]
      rw [iha, meOp_cg A bot _ iga, hbproj]
      exact ⟨rfl, op_nonguard A bot _ _ iga⟩

theorem evalG_at_c (γ : ℕ → ME D) (hc : γ 0 = .c) : ∀ t : BT, t.hasG = false →
    (trG t).eval (meOp A bot) γ = .cg ((curAlg A bot).ev t) ∧
    isGuardPap ((curAlg A bot).ev t).1 = false
  | .k s, h => by
      have hs : isGuard s = false := by simpa [BT.hasG] using h
      exact ⟨tag_at_c A bot γ hc s, cst_nonguard A bot s hs⟩
  | .ap a b, h => by
      simp only [BT.hasG, Bool.or_eq_false_iff] at h
      obtain ⟨iha, iga⟩ := evalG_at_c γ hc a h.1
      obtain ⟨ihb, -⟩ := evalG_at_c γ hc b h.2
      simp only [trG, MagmaTerm.eval, BAlg.ev]
      rw [iha, ihb, meOp_cg A bot _ iga]
      exact ⟨rfl, op_nonguard A bot _ _ iga⟩

theorem mem_gRule (a : Fin 19) : gRule a ∈ RS :=
  List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a, List.mem_finRange a, rfl⟩))

theorem cur_f (hfg : ∀ (a : Fin 19) (args : Fin 1 → D), A.fn (.f a) args = args 0 ∧
    A.fn (.g a) args = args 0) (ρ : Fin 19) (y : Fin 1 → CG D) :
    (curAlg A bot).src.fn (.f ρ) y = y 0 := by
  apply Subtype.ext
  rw [src_fn_f, (hfg ρ _).1]
  generalize (y 0).1 = z
  cases z <;> simp [Cur.isVal, Cur.get]

/-- The extended magma satisfies the 19 constant-free identities. -/
theorem me_models (hS : StrictModel A bot)
    (hfg : ∀ (a : Fin 19) (args : Fin 1 → D), A.fn (.f a) args = args 0 ∧
      A.fn (.g a) args = args 0) : MModels (meOp A bot) E := by
  intro r hr γ
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨hwb, hws, hvb, hvs, hkb, hks, -, -, -, -⟩ := check_shapes a
  by_cases hc : γ 0 = .c
  · simp only
    rw [(eval_at_c A bot γ hc _ hwb hvb).1, (eval_at_c A bot γ hc _ hws hvs).1,
      BAlg.evP_encP, BAlg.evP_encP]
    congr 1
    have hm := models_curried A bot hS (gRule a) (mem_gRule a) (fun n => proj (γ (n + 1)))
    rwa [show (gRule a).lhs = guardP a (bigP a) from rfl,
      show (gRule a).rhs = guardP a (smallP a) from rfl,
      evalP_guardP _ (cur_f A bot hfg) a, evalP_guardP _ (cur_f A bot hfg) a] at hm
  · simp only
    rw [eval_junk_base A bot γ hc _ hkb, eval_junk_base A bot γ hc _ hks]

end Reject

/-! ## 5. The theorem -/

theorem finSepM_of_reject {e : ℕ} (h : 1 ∈ U e) : FinSepM E (qIn e) qAcc := by
  obtain ⟨D, hD, A, bot, hS, hfg, hne⟩ := strict_finite_of_reject h
  refine ⟨ME D, inferInstance, meOp A bot, me_models A bot hS hfg, fun _ => .c, ?_⟩
  rw [qIn, qAcc, (evalG_at_c A bot _ rfl _ (enc_noG _ (inputT_noGuard _ (dataG_enCode cU) e))).1,
    (evalG_at_c A bot _ rfl _ (by simp [enc, accT, BT.hasG, isGuard])).1]
  intro heq
  exact curried_sep A bot hne (ME.cg.inj heq)

theorem not_finSepM_of_accept {e : ℕ} (h : 0 ∈ U e) : ¬ FinSepM E (qIn e) qAcc := fun hM =>
  not_finSep_of_accept h (finSep_of_finSepM (inputT_noGuard _ (dataG_enCode cU) e)
    (by simp [accT, GT.hasGuard, isGuard]) hM)

theorem finSepM_not_computable : ¬ ComputablePred (fun e => FinSepM E (qIn e) qAcc) := by
  intro hc
  exact U_inseparable ⟨fun e => ¬ FinSepM E (qIn e) qAcc, hc.not,
    fun e h => not_finSepM_of_accept h, fun e h hn => hn (finSepM_of_reject h)⟩

/-- A fixed list
`E` of 19 identities in one binary operation, with no constants and at most nine variables, and two computable families of terms in one variable, such that "some finite magma satisfying `E`
separates `qIn e` from `qAcc`" is not computable in `e`. When the machine accepts, every model of
`E` identifies the two terms, not only the finite ones. -/
theorem constfree_fixed_system :
    E.length = 19 ∧
    (∀ r ∈ E, ∀ n, 9 ≤ n → r.1.occurs n = false ∧ r.2.occurs n = false) ∧
    (∀ e n, n ≠ 0 → (qIn e).occurs n = false ∧ qAcc.occurs n = false) ∧
    ¬ ComputablePred (fun e => FinSepM E (qIn e) qAcc) := by
  refine ⟨E_length, ?_, fun e n hn => ⟨trG_occurs n hn _, trG_occurs n hn _⟩,
    finSepM_not_computable⟩
  intro r hr n hn
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hr
  obtain ⟨-, -, -, -, -, -, hlb, hls, -, -⟩ := check_shapes a
  exact ⟨tr_occurs_ge n hn _ hlb, tr_occurs_ge n hn _ hls⟩

end Mettapedia.UniversalAlgebra.FiniteSeparation.Encodings.BinaryConstantFree
