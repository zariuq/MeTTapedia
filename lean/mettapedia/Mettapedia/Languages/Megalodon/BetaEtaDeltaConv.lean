module

public import Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
public import Mettapedia.Languages.Megalodon.KernelExactAdmission

/-!
# Plain-Function βηδ-Conversion for Megalodon (`BetaEtaDeltaConv`)

States Megalodon's conversion **without** the compiled module's tries, lists, spines, or WHNF
machines: just term/type β and η (reusing `EConv` from `PolymorphicBetaEtaConfluence` directly)
together with one-step definition unfolding (`Delta1 defs`) parameterized by a plain lookup
function `defs : Name → Option ETm` (and its `Tm`-level companion `TmBetaEtaDeltaConv` over
`Name → Option Tm`).

## Main Results

1. **Pure Specification (`Delta1`, `DeltaStar`, `DeltaNormal`, `BetaEtaDeltaConv`)**:
   - `Delta1 defs`: one-step unfolding of `.named n ↦ b` whenever `defs n = some b`, closed under
     all term constructors.
   - `BetaEtaDeltaConv defs`: equivalence closure of `EConv` (β + tβ + η + tη) and `Delta1 defs`,
     proved closed under all term constructors and equal to `Relation.EqvGen (EStep ∪ Delta1 defs)`.
2. **Total δ-Expansion & Exact Projection (`DeltaExpand`, `betaEtaDeltaConv_iff_eConv_deltaExpand`)**:
   - Unconditionally: `DeltaExpand defs u d ↔ DeltaStar defs u d ∧ DeltaNormal defs d`.
   - Under closed acyclic `defs` (`ClosedDefs defs`, `AcyclicDefs defs`):
     `BetaEtaDeltaConv defs u v ↔ EConv du dv` whenever `DeltaExpand defs u du` and
     `DeltaExpand defs v dv`, yielding βηδ Church-Rosser confluence (`betaEtaDeltaConv_church_rosser`).
3. **Agreement with `TmDeltaTT`**:
   - For `defsOfTermTrie tt`: `TmDeltaTT tt m d` implies both `DeltaExpand` and
     `DeltaStar ∧ DeltaNormal`, and under `DefAcyclic tt`:
     - `DeltaStar (defsOfTermTrie tt) (erase m) u ∧ DeltaNormal (defsOfTermTrie tt) u ↔ ∃ d, TmDeltaTT tt m d ∧ u = erase d`
     - `BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) ↔ EConv (erase da) (erase db)`
     - `BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) ↔ erase xa = erase xb` for `TmNormTT` normal forms.
4. **Agreement with `ConvLazy`**:
   - **Soundness (untyped, `DefAcyclic`):** `ConvLazy tt a b .t → BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b)`.
   - **No false negatives (same-typed / genProp, `DefAcyclic`):** `ConvLazy env.tt a b .f → ¬ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`.
   - **Exact equivalence (same-typed / genProp, `RankedAcyclic`):**
     `ConvLazy env.tt a b .t ↔ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`
     (plus convenience corollaries for `TmInferEnv` + `tmProt` and `TmIsPropEnv` + `tmProt`).
5. **Positive & Negative Controls + Strict Axiom Audit** (`[propext, Classical.choice, Quot.sound]`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.PlainConversion

open Mettapedia.Languages.Megalodon.RuleModuleBindings
  (UNat MBool Name Tp Tm tpEq_iff tmEq_iff)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleLazyConvComplete
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Logic.PolymorphicBetaEtaConfluence

/-! ## Section 1: Pure `ETm` Predicates (`eMentions`, `eftv`, `ClosedDefs`, `AcyclicDefs`) -/

/-- Whether the named constant `k` occurs anywhere in an erased term `u : ETm`. -/
def eMentions (k : Name) : ETm → Bool
  | .db _ => false
  | .atom (.named n) => n == k
  | .atom (.prim _) => false
  | .app f x => eMentions k f || eMentions k x
  | .lam b => eMentions k b
  | .typeApp f _ => eMentions k f
  | .typeLam b => eMentions k b
  | .unary op _ => nomatch op
  | .bin _ p q => eMentions k p || eMentions k q
  | .bind _ _ b => eMentions k b
  | .tbind _ b => eMentions k b

@[simp] theorem eMentions_erase (k : Name) (m : Tm) :
    eMentions k (erase m) = tmMentions k m := by
  induction m with
  | db _ => rfl
  | named _ => rfl
  | prim _ => rfl
  | app f x ihf ihx => simp [erase, eMentions, tmMentions, ihf, ihx]
  | lam _ b ih => simpa [erase, eMentions, tmMentions] using ih
  | imp p q ihp ihq => simp [erase, ETm.imp, eMentions, tmMentions, ihp, ihq]
  | all _ b ih => simpa [erase, ETm.all, eMentions, tmMentions] using ih
  | typeApp f _ ih => simpa [erase, eMentions, tmMentions] using ih
  | typeLam b ih => simpa [erase, eMentions, tmMentions] using ih
  | typeAll b ih => simpa [erase, ETm.typeAll, eMentions, tmMentions] using ih

/-- Strict upper bound on free type-variable indices occurring in an erased term `u : ETm`. -/
def eftv : ETm → Nat
  | .db _ => 0
  | .atom _ => 0
  | .app f x => max (eftv f) (eftv x)
  | .lam b => eftv b
  | .typeApp f a => max (eftv f) (tpFtv a)
  | .typeLam b => eftv b - 1
  | .unary op _ => nomatch op
  | .bin _ p q => max (eftv p) (eftv q)
  | .bind _ a b => max (tpFtv a) (eftv b)
  | .tbind _ b => eftv b - 1

theorem eftv_erase_le (m : Tm) : eftv (erase m) ≤ tmFtv m := by
  induction m with
  | db _ | named _ | prim _ => exact Nat.le_refl 0
  | app f x ihf ihx =>
    simp only [erase, eftv, tmFtv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihf (Nat.le_max_left _ _),
      Nat.le_trans ihx (Nat.le_max_right _ _)⟩
  | lam _ b ih =>
    simp only [erase, eftv, tmFtv]
    exact Nat.le_trans ih (Nat.le_max_right _ _)
  | imp p q ihp ihq =>
    simp only [erase, ETm.imp, eftv, tmFtv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihp (Nat.le_max_left _ _),
      Nat.le_trans ihq (Nat.le_max_right _ _)⟩
  | all _ b ih =>
    simp only [erase, ETm.all, eftv, tmFtv]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | typeApp f _ ih =>
    simp only [erase, eftv, tmFtv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | typeLam b ih =>
    simp only [erase, eftv, tmFtv]; omega
  | typeAll b ih =>
    simp only [erase, ETm.typeAll, eftv, tmFtv]; omega

theorem eshift_efv_noop {c k : Nat} {u : ETm} (h : efv u ≤ c) : eshift c k u = u := by
  induction u generalizing c with
  | db i =>
    simp only [efv, pfv] at h
    simp only [eshift, pshift]
    have hlt : i < c := by omega
    simp [hlt]
  | atom _ => rfl
  | app f x ihf ihx =>
    simp only [efv, pfv, Nat.max_le] at h
    simp [eshift, pshift, ihf h.1, ihx h.2]
  | lam b ih =>
    simp only [efv, pfv] at h
    exact congrArg PolyTm.lam (ih (c := c + 1) (by dsimp only [efv]; omega))
  | typeApp f a ih =>
    simp only [efv, pfv] at h
    simp [eshift, pshift, ih h]
  | typeLam b ih =>
    simp only [efv, pfv] at h
    simp [eshift, pshift, ih h]
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    simp only [efv, pfv, Nat.max_le] at h
    simp [eshift, pshift, ihp h.1, ihq h.2]
  | bind op a b ih =>
    simp only [efv, pfv] at h
    exact congrArg (PolyTm.bind op a) (ih (c := c + 1) (by dsimp only [efv]; omega))
  | tbind op b ih =>
    simp only [efv, pfv] at h
    simp [eshift, pshift, ih h]

theorem etshift_eftv_noop {c k : Nat} {u : ETm} (h : eftv u ≤ c) : etshift c k u = u := by
  induction u generalizing c with
  | db _ | atom _ => rfl
  | app f x ihf ihx =>
    simp only [eftv, Nat.max_le] at h
    simp [etshift, ptshift, ihf h.1, ihx h.2]
  | lam b ih =>
    simp only [eftv] at h
    simp [etshift, ptshift, ih h]
  | typeApp f a ih =>
    simp only [eftv, Nat.max_le] at h
    have hf := ih h.1
    simp only [etshift, ptshift] at hf ⊢
    rw [hf]
    exact congrArg (PolyTm.typeApp f) (tpShift_ftv_noop h.2)
  | typeLam b ih =>
    simp only [eftv] at h
    simp [etshift, ptshift, ih (c := c + 1) (by omega)]
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    simp only [eftv, Nat.max_le] at h
    simp [etshift, ptshift, ihp h.1, ihq h.2]
  | bind op a b ih =>
    simp only [eftv, Nat.max_le] at h
    have hb := ih h.2
    simp only [etshift, ptshift] at hb ⊢
    rw [hb]
    exact congrArg (fun x => PolyTm.bind op x b) (tpShift_ftv_noop h.1)
  | tbind op b ih =>
    simp only [eftv] at h
    simp [etshift, ptshift, ih (c := c + 1) (by omega)]

theorem etinst_eftv_noop {d : Nat} {t : Tp} {u : ETm} (h : eftv u ≤ d) : etinst d t u = u := by
  induction u generalizing d t with
  | db _ | atom _ => rfl
  | app f x ihf ihx =>
    simp only [eftv, Nat.max_le] at h
    simp [etinst, ptinst, ihf h.1, ihx h.2]
  | lam b ih =>
    simp only [eftv] at h
    simp [etinst, ptinst, ih h]
  | typeApp f a ih =>
    simp only [eftv, Nat.max_le] at h
    have hf := ih (t := t) h.1
    simp only [etinst, ptinst] at hf ⊢
    rw [hf]
    exact congrArg (PolyTm.typeApp f) (tpInst_ftv_noop h.2)
  | typeLam b ih =>
    simp only [eftv] at h
    simp [etinst, ptinst, ih (d := d + 1) (by omega)]
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    simp only [eftv, Nat.max_le] at h
    simp [etinst, ptinst, ihp h.1, ihq h.2]
  | bind op a b ih =>
    simp only [eftv, Nat.max_le] at h
    have hb := ih (t := t) h.2
    simp only [etinst, ptinst] at hb ⊢
    rw [hb]
    exact congrArg (fun x => PolyTm.bind op x b) (tpInst_ftv_noop h.1)
  | tbind op b ih =>
    simp only [eftv] at h
    simp [etinst, ptinst, ih (d := d + 1) (by omega)]

/-- Every body in the plain definition map `defs : Name → Option ETm` is closed in both term
and type variables. -/
def ClosedDefs (defs : Name → Option ETm) : Prop :=
  ∀ n b, defs n = some b → efv b = 0 ∧ eftv b = 0

/-- Direct dependency edge `DefEdge defs m n`: `n` unfolds to a body mentioning `m`. -/
def DefEdge (defs : Name → Option ETm) (m n : Name) : Prop :=
  ∃ b, defs n = some b ∧ eMentions m b = true

/-- Well-foundedness (acyclicity) of the plain definition map `defs : Name → Option ETm`. -/
def AcyclicDefs (defs : Name → Option ETm) : Prop :=
  ∀ n : Name, Acc (DefEdge defs) n

/-! ## Section 2: Pure βηδ-Conversion (`Delta1`, `DeltaStar`, `DeltaNormal`, `BetaEtaDeltaConv`) -/

/-- One-step definition unfolding (`δ`-reduction) under a plain lookup function
`defs : Name → Option ETm`, with no tries, lists, or module machinery. -/
inductive Delta1 (defs : Name → Option ETm) : ETm → ETm → Prop
  | unfold {n : Name} {body : ETm} : defs n = some body → Delta1 defs (.named n) body
  | appL {f f' x : ETm} : Delta1 defs f f' → Delta1 defs (.app f x) (.app f' x)
  | appR {f x x' : ETm} : Delta1 defs x x' → Delta1 defs (.app f x) (.app f x')
  | lam {b b' : ETm} : Delta1 defs b b' → Delta1 defs (.lam b) (.lam b')
  | impL {p p' q : ETm} : Delta1 defs p p' → Delta1 defs (.imp p q) (.imp p' q)
  | impR {p q q' : ETm} : Delta1 defs q q' → Delta1 defs (.imp p q) (.imp p q')
  | all {a : Tp} {b b' : ETm} : Delta1 defs b b' → Delta1 defs (.all a b) (.all a b')
  | typeApp {f f' : ETm} {a : Tp} : Delta1 defs f f' → Delta1 defs (.typeApp f a) (.typeApp f' a)
  | typeLam {b b' : ETm} : Delta1 defs b b' → Delta1 defs (.typeLam b) (.typeLam b')
  | typeAll {b b' : ETm} : Delta1 defs b b' → Delta1 defs (.typeAll b) (.typeAll b')

/-- Reflexive-transitive closure of one-step definition unfolding (`δ*`). -/
abbrev DeltaStar (defs : Name → Option ETm) : ETm → ETm → Prop :=
  Relation.ReflTransGen (Delta1 defs)

/-- A term is δ-normal when no definition in `defs` can be unfolded inside it. -/
def DeltaNormal (defs : Name → Option ETm) (u : ETm) : Prop :=
  ∀ v, ¬ Delta1 defs u v

theorem deltaStar_app {defs : Name → Option ETm} {f f' x x' : ETm}
    (hf : DeltaStar defs f f') (hx : DeltaStar defs x x') :
    DeltaStar defs (.app f x) (.app f' x') := by
  have h1 : DeltaStar defs (.app f x) (.app f' x) := by
    induction hf with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (.appL hstep)
  have h2 : DeltaStar defs (.app f' x) (.app f' x') := by
    induction hx with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (.appR hstep)
  exact h1.trans h2

theorem deltaStar_lam {defs : Name → Option ETm} {b b' : ETm} (hb : DeltaStar defs b b') :
    DeltaStar defs (.lam b) (.lam b') := by
  induction hb with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.lam hstep)

theorem deltaStar_imp {defs : Name → Option ETm} {p p' q q' : ETm}
    (hp : DeltaStar defs p p') (hq : DeltaStar defs q q') :
    DeltaStar defs (.imp p q) (.imp p' q') := by
  have h1 : DeltaStar defs (.imp p q) (.imp p' q) := by
    induction hp with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (.impL hstep)
  have h2 : DeltaStar defs (.imp p' q) (.imp p' q') := by
    induction hq with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (.impR hstep)
  exact h1.trans h2

theorem deltaStar_all {defs : Name → Option ETm} {a : Tp} {b b' : ETm} (hb : DeltaStar defs b b') :
    DeltaStar defs (.all a b) (.all a b') := by
  induction hb with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.all hstep)

theorem deltaStar_typeApp {defs : Name → Option ETm} {f f' : ETm} {a : Tp}
    (hf : DeltaStar defs f f') :
    DeltaStar defs (.typeApp f a) (.typeApp f' a) := by
  induction hf with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.typeApp hstep)

theorem deltaStar_typeLam {defs : Name → Option ETm} {b b' : ETm} (hb : DeltaStar defs b b') :
    DeltaStar defs (.typeLam b) (.typeLam b') := by
  induction hb with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.typeLam hstep)

theorem deltaStar_typeAll {defs : Name → Option ETm} {b b' : ETm} (hb : DeltaStar defs b b') :
    DeltaStar defs (.typeAll b) (.typeAll b') := by
  induction hb with
  | refl => exact .refl
  | tail _ hstep ih => exact .tail ih (.typeAll hstep)

theorem deltaNormal_iff_no_defined (defs : Name → Option ETm) (u : ETm) :
    DeltaNormal defs u ↔ ∀ n, eMentions n u = true → defs n = none := by
  induction u with
  | db _ =>
    constructor
    · intro _ _ h; cases h
    · intro _ v hv; cases hv
  | atom a =>
    cases a with
    | prim _ =>
      constructor
      · intro _ _ h; cases h
      · intro _ v hv; cases hv
    | named n =>
      constructor
      · intro hn k hk
        simp only [eMentions, beq_iff_eq] at hk
        subst hk
        cases hd : defs n with
        | none => rfl
        | some b => exact False.elim (hn b (.unfold hd))
      · intro h v hv
        cases hv with
        | unfold hd =>
          have hnone := h n (by simp [eMentions])
          rw [hnone] at hd; cases hd
  | app f x ihf ihx =>
    constructor
    · intro h n hn
      simp only [eMentions, Bool.or_eq_true] at hn
      rcases hn with hnf | hnx
      · exact ihf.mp (fun v hv => h _ (.appL hv)) n hnf
      · exact ihx.mp (fun v hv => h _ (.appR hv)) n hnx
    · intro h v hv
      cases hv with
      | appL hf => exact ihf.mpr (fun n hn => h n (by simp [eMentions, hn])) _ hf
      | appR hx => exact ihx.mpr (fun n hn => h n (by simp [eMentions, hn])) _ hx
  | lam b ih =>
    constructor
    · intro h n hn
      exact ih.mp (fun v hv => h _ (.lam hv)) n hn
    · intro h v hv
      cases hv with
      | lam hb => exact ih.mpr h _ hb
  | typeApp f a ih =>
    constructor
    · intro h n hn
      exact ih.mp (fun v hv => h _ (.typeApp hv)) n hn
    · intro h v hv
      cases hv with
      | typeApp hf => exact ih.mpr h _ hf
  | typeLam b ih =>
    constructor
    · intro h n hn
      exact ih.mp (fun v hv => h _ (.typeLam hv)) n hn
    · intro h v hv
      cases hv with
      | typeLam hb => exact ih.mpr h _ hb
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    cases op
    constructor
    · intro h n hn
      simp only [eMentions, Bool.or_eq_true] at hn
      rcases hn with hnp | hnq
      · exact ihp.mp (fun v hv => h _ (.impL hv)) n hnp
      · exact ihq.mp (fun v hv => h _ (.impR hv)) n hnq
    · intro h v hv
      cases hv with
      | impL hp => exact ihp.mpr (fun n hn => h n (by simp [eMentions, hn])) _ hp
      | impR hq => exact ihq.mpr (fun n hn => h n (by simp [eMentions, hn])) _ hq
  | bind op a b ih =>
    cases op
    constructor
    · intro h n hn
      exact ih.mp (fun v hv => h _ (.all hv)) n hn
    · intro h v hv
      cases hv with
      | all hb => exact ih.mpr h _ hb
  | tbind op b ih =>
    cases op
    constructor
    · intro h n hn
      exact ih.mp (fun v hv => h _ (.typeAll hv)) n hn
    · intro h v hv
      cases hv with
      | typeAll hb => exact ih.mpr h _ hb

/-- **Megalodon βηδ-Conversion** parameterized by a plain definition function
`defs : Name → Option ETm`: reuses `EConv` directly for term/type β and η, joined with
one-step definition unfolding `Delta1 defs`. -/
inductive BetaEtaDeltaConv (defs : Name → Option ETm) : ETm → ETm → Prop
  | ofEConv {u v : ETm} : EConv u v → BetaEtaDeltaConv defs u v
  | delta {u v : ETm} : Delta1 defs u v → BetaEtaDeltaConv defs u v
  | symm {u v : ETm} : BetaEtaDeltaConv defs u v → BetaEtaDeltaConv defs v u
  | trans {u v w : ETm} :
      BetaEtaDeltaConv defs u v → BetaEtaDeltaConv defs v w → BetaEtaDeltaConv defs u w

namespace BetaEtaDeltaConv

theorem refl {defs : Name → Option ETm} {u : ETm} : BetaEtaDeltaConv defs u u :=
  .ofEConv .refl

theorem unfold {defs : Name → Option ETm} {n : Name} {body : ETm} (h : defs n = some body) :
    BetaEtaDeltaConv defs (.named n) body :=
  .delta (.unfold h)

theorem ofDeltaStar {defs : Name → Option ETm} {u v : ETm} (h : DeltaStar defs u v) :
    BetaEtaDeltaConv defs u v := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact .trans ih (.delta hstep)

theorem beta {defs : Name → Option ETm} (b x : ETm) :
    BetaEtaDeltaConv defs (.app (.lam b) x) (einst 0 x b) :=
  .ofEConv (.step (Or.inl (.beta (eParBeta_refl b) (eParBeta_refl x))))

theorem tbeta {defs : Name → Option ETm} (b : ETm) (a : Tp) :
    BetaEtaDeltaConv defs (.typeApp (.typeLam b) a) (etinst 0 a b) :=
  .ofEConv (.step (Or.inl (.tbeta (eParBeta_refl b))))

theorem eta {defs : Name → Option ETm} (f : ETm) :
    BetaEtaDeltaConv defs (.lam (.app (eshift 0 1 f) (.db 0))) f :=
  .ofEConv (.step (Or.inr .eta))

theorem teta {defs : Name → Option ETm} (f : ETm) :
    BetaEtaDeltaConv defs (.typeLam (.typeApp (etshift 0 1 f) (.var .z))) f :=
  .ofEConv (.step (Or.inr .teta))

theorem appL {defs : Name → Option ETm} {f f' x : ETm} (hf : BetaEtaDeltaConv defs f f') :
    BetaEtaDeltaConv defs (.app f x) (.app f' x) := by
  induction hf with
  | ofEConv h => exact .ofEConv (eConv_app h .refl)
  | delta h => exact .delta (.appL h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem appR {defs : Name → Option ETm} {f x x' : ETm} (hx : BetaEtaDeltaConv defs x x') :
    BetaEtaDeltaConv defs (.app f x) (.app f x') := by
  induction hx with
  | ofEConv h => exact .ofEConv (eConv_app .refl h)
  | delta h => exact .delta (.appR h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem app {defs : Name → Option ETm} {f f' x x' : ETm}
    (hf : BetaEtaDeltaConv defs f f') (hx : BetaEtaDeltaConv defs x x') :
    BetaEtaDeltaConv defs (.app f x) (.app f' x') :=
  .trans (appL hf) (appR hx)

theorem lam {defs : Name → Option ETm} {b b' : ETm} (hb : BetaEtaDeltaConv defs b b') :
    BetaEtaDeltaConv defs (.lam b) (.lam b') := by
  induction hb with
  | ofEConv h => exact .ofEConv (eConv_lam h)
  | delta h => exact .delta (.lam h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem impL {defs : Name → Option ETm} {p p' q : ETm} (hp : BetaEtaDeltaConv defs p p') :
    BetaEtaDeltaConv defs (.imp p q) (.imp p' q) := by
  induction hp with
  | ofEConv h => exact .ofEConv (eConv_imp h .refl)
  | delta h => exact .delta (.impL h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem impR {defs : Name → Option ETm} {p q q' : ETm} (hq : BetaEtaDeltaConv defs q q') :
    BetaEtaDeltaConv defs (.imp p q) (.imp p q') := by
  induction hq with
  | ofEConv h => exact .ofEConv (eConv_imp .refl h)
  | delta h => exact .delta (.impR h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem imp {defs : Name → Option ETm} {p p' q q' : ETm}
    (hp : BetaEtaDeltaConv defs p p') (hq : BetaEtaDeltaConv defs q q') :
    BetaEtaDeltaConv defs (.imp p q) (.imp p' q') :=
  .trans (impL hp) (impR hq)

theorem all {defs : Name → Option ETm} {a : Tp} {b b' : ETm} (hb : BetaEtaDeltaConv defs b b') :
    BetaEtaDeltaConv defs (.all a b) (.all a b') := by
  induction hb with
  | ofEConv h => exact .ofEConv (eConv_all h)
  | delta h => exact .delta (.all h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem typeApp {defs : Name → Option ETm} {f f' : ETm} {a : Tp}
    (hf : BetaEtaDeltaConv defs f f') :
    BetaEtaDeltaConv defs (.typeApp f a) (.typeApp f' a) := by
  induction hf with
  | ofEConv h => exact .ofEConv (eConv_typeApp h)
  | delta h => exact .delta (.typeApp h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem typeLam {defs : Name → Option ETm} {b b' : ETm} (hb : BetaEtaDeltaConv defs b b') :
    BetaEtaDeltaConv defs (.typeLam b) (.typeLam b') := by
  induction hb with
  | ofEConv h => exact .ofEConv (eConv_typeLam h)
  | delta h => exact .delta (.typeLam h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

theorem typeAll {defs : Name → Option ETm} {b b' : ETm} (hb : BetaEtaDeltaConv defs b b') :
    BetaEtaDeltaConv defs (.typeAll b) (.typeAll b') := by
  induction hb with
  | ofEConv h => exact .ofEConv (eConv_typeAll h)
  | delta h => exact .delta (.typeAll h)
  | symm _ ih => exact .symm ih
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2

end BetaEtaDeltaConv

/-- `BetaEtaDeltaConv defs` coincides with the equivalence closure of `EStep ∨ Delta1 defs`. -/
theorem betaEtaDeltaConv_iff_eqvGen (defs : Name → Option ETm) (u v : ETm) :
    BetaEtaDeltaConv defs u v ↔ Relation.EqvGen (fun x y => EStep x y ∨ Delta1 defs x y) u v := by
  constructor
  · intro h
    induction h with
    | ofEConv he =>
      have hq := eConv_to_eqvGen he
      clear he
      induction hq with
      | rel _ _ hs => exact .rel _ _ (Or.inl hs)
      | refl _ => exact .refl _
      | symm _ _ _ ih => exact .symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
    | delta hd => exact .rel _ _ (Or.inr hd)
    | symm _ ih => exact .symm _ _ ih
    | trans _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  · intro h
    induction h with
    | rel _ _ hs =>
      rcases hs with hbe | hd
      · exact .ofEConv (.step hbe)
      · exact .delta hd
    | refl _ => exact .refl
    | symm _ _ _ ih => exact .symm ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans ih1 ih2

/-- Convenience wrapper for callers providing a plain `Name → Option Tm` map on raw `Tm` terms. -/
def defsOfTm (defs : Name → Option Tm) : Name → Option ETm :=
  fun n => (defs n).map erase

/-- Raw `Tm`-level βηδ-conversion via erasure under a plain `Name → Option Tm` map. -/
def TmBetaEtaDeltaConv (defs : Name → Option Tm) (a b : Tm) : Prop :=
  BetaEtaDeltaConv (defsOfTm defs) (erase a) (erase b)

/-! ## Section 3: Total δ-Expansion (`DeltaExpand`) & Projection onto `EConv` -/

/-- Complete recursive δ-expansion on `ETm` under a plain lookup function `defs`. -/
inductive DeltaExpand (defs : Name → Option ETm) : ETm → ETm → Prop
  | db {i : Nat} : DeltaExpand defs (.db i) (.db i)
  | prim {i : UNat} : DeltaExpand defs (.prim i) (.prim i)
  | namedNone {n : Name} : defs n = none → DeltaExpand defs (.named n) (.named n)
  | namedSome {n : Name} {b d : ETm} :
      defs n = some b → DeltaExpand defs b d → DeltaExpand defs (.named n) d
  | app {f x df dx : ETm} :
      DeltaExpand defs f df → DeltaExpand defs x dx → DeltaExpand defs (.app f x) (.app df dx)
  | lam {b db : ETm} : DeltaExpand defs b db → DeltaExpand defs (.lam b) (.lam db)
  | imp {p q dp dq : ETm} :
      DeltaExpand defs p dp → DeltaExpand defs q dq → DeltaExpand defs (.imp p q) (.imp dp dq)
  | all {a : Tp} {b db : ETm} :
      DeltaExpand defs b db → DeltaExpand defs (.all a b) (.all a db)
  | typeApp {f df : ETm} {a : Tp} :
      DeltaExpand defs f df → DeltaExpand defs (.typeApp f a) (.typeApp df a)
  | typeLam {b db : ETm} : DeltaExpand defs b db → DeltaExpand defs (.typeLam b) (.typeLam db)
  | typeAll {b db : ETm} : DeltaExpand defs b db → DeltaExpand defs (.typeAll b) (.typeAll db)

theorem deltaExpand_unique {defs : Name → Option ETm} {u d1 d2 : ETm}
    (h1 : DeltaExpand defs u d1) (h2 : DeltaExpand defs u d2) : d1 = d2 := by
  induction h1 generalizing d2 with
  | db => cases h2; rfl
  | prim => cases h2; rfl
  | namedNone hn =>
    cases h2 with
    | namedNone _ => rfl
    | namedSome hs _ => rw [hn] at hs; cases hs
  | namedSome hs _ ih =>
    cases h2 with
    | namedNone hn => rw [hn] at hs; cases hs
    | namedSome hs2 h2' =>
      rw [hs] at hs2; cases hs2
      exact ih h2'
  | app _ _ ihf ihx =>
    cases h2 with | app hf2 hx2 => rw [ihf hf2, ihx hx2]
  | lam _ ih =>
    cases h2 with | lam hb2 => rw [ih hb2]
  | imp _ _ ihp ihq =>
    cases h2 with | imp hp2 hq2 => rw [ihp hp2, ihq hq2]
  | all _ ih =>
    cases h2 with | all hb2 => rw [ih hb2]
  | typeApp _ ih =>
    cases h2 with | typeApp hf2 => rw [ih hf2]
  | typeLam _ ih =>
    cases h2 with | typeLam hb2 => rw [ih hb2]
  | typeAll _ ih =>
    cases h2 with | typeAll hb2 => rw [ih hb2]

theorem deltaExpand_exists_of_acyclic {defs : Name → Option ETm} (hacyc : AcyclicDefs defs)
    (u : ETm) : ∃ d, DeltaExpand defs u d := by
  have hnamed : ∀ n : Name, ∃ d, DeltaExpand defs (.named n) d := by
    intro n
    induction hacyc n with
    | intro n _ ih =>
      have hsub : ∀ t : ETm, (∀ k, eMentions k t = true → DefEdge defs k n) →
          ∃ d, DeltaExpand defs t d := by
        intro t
        induction t with
        | db i => intro _; exact ⟨.db i, .db⟩
        | atom a =>
          cases a with
          | prim i => intro _; exact ⟨.prim i, .prim⟩
          | named k => intro hdeps; exact ih k (hdeps k (by simp [eMentions]))
        | app f x ihf ihx =>
          intro hdeps
          obtain ⟨df, hdf⟩ := ihf (fun k hk => hdeps k (by simp [eMentions, hk]))
          obtain ⟨dx, hdx⟩ := ihx (fun k hk => hdeps k (by simp [eMentions, hk]))
          exact ⟨.app df dx, .app hdf hdx⟩
        | lam b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k hk)
          exact ⟨.lam db, .lam hdb⟩
        | typeApp f a ihf =>
          intro hdeps
          obtain ⟨df, hdf⟩ := ihf (fun k hk => hdeps k hk)
          exact ⟨.typeApp df a, .typeApp hdf⟩
        | typeLam b ihb =>
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k hk)
          exact ⟨.typeLam db, .typeLam hdb⟩
        | unary op _ => exact nomatch op
        | bin op p q ihp ihq =>
          cases op
          intro hdeps
          obtain ⟨dp, hdp⟩ := ihp (fun k hk => hdeps k (by simp [eMentions, hk]))
          obtain ⟨dq, hdq⟩ := ihq (fun k hk => hdeps k (by simp [eMentions, hk]))
          exact ⟨.imp dp dq, .imp hdp hdq⟩
        | bind op a b ihb =>
          cases op
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k hk)
          exact ⟨.all a db, .all hdb⟩
        | tbind op b ihb =>
          cases op
          intro hdeps
          obtain ⟨db, hdb⟩ := ihb (fun k hk => hdeps k hk)
          exact ⟨.typeAll db, .typeAll hdb⟩
      cases hd : defs n with
      | none => exact ⟨.named n, .namedNone hd⟩
      | some b =>
        obtain ⟨db, hdb⟩ := hsub b (fun k hk => ⟨b, hd, hk⟩)
        exact ⟨db, .namedSome hd hdb⟩
  induction u with
  | db i => exact ⟨.db i, .db⟩
  | atom a =>
    cases a with
    | prim i => exact ⟨.prim i, .prim⟩
    | named n => exact hnamed n
  | app f x ihf ihx =>
    obtain ⟨df, hdf⟩ := ihf; obtain ⟨dx, hdx⟩ := ihx
    exact ⟨.app df dx, .app hdf hdx⟩
  | lam b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.lam db, .lam hdb⟩
  | typeApp f a ihf => obtain ⟨df, hdf⟩ := ihf; exact ⟨.typeApp df a, .typeApp hdf⟩
  | typeLam b ihb => obtain ⟨db, hdb⟩ := ihb; exact ⟨.typeLam db, .typeLam hdb⟩
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    cases op
    obtain ⟨dp, hdp⟩ := ihp; obtain ⟨dq, hdq⟩ := ihq
    exact ⟨.imp dp dq, .imp hdp hdq⟩
  | bind op a b ihb =>
    cases op; obtain ⟨db, hdb⟩ := ihb; exact ⟨.all a db, .all hdb⟩
  | tbind op b ihb =>
    cases op; obtain ⟨db, hdb⟩ := ihb; exact ⟨.typeAll db, .typeAll hdb⟩

theorem deltaExpand_to_deltaStar {defs : Name → Option ETm} {u d : ETm}
    (h : DeltaExpand defs u d) : DeltaStar defs u d := by
  induction h with
  | db | prim | namedNone => exact .refl
  | namedSome hs _ ih => exact .head (.unfold hs) ih
  | app _ _ ihf ihx => exact deltaStar_app ihf ihx
  | lam _ ih => exact deltaStar_lam ih
  | imp _ _ ihp ihq => exact deltaStar_imp ihp ihq
  | all _ ih => exact deltaStar_all ih
  | typeApp _ ih => exact deltaStar_typeApp ih
  | typeLam _ ih => exact deltaStar_typeLam ih
  | typeAll _ ih => exact deltaStar_typeAll ih

theorem deltaExpand_normal {defs : Name → Option ETm} {u d : ETm}
    (h : DeltaExpand defs u d) : DeltaNormal defs d := by
  rw [deltaNormal_iff_no_defined]
  induction h with
  | db | prim => intro _ hm; cases hm
  | namedNone hn =>
    intro k hm; simp only [eMentions, beq_iff_eq] at hm; subst hm; exact hn
  | namedSome _ _ ih => exact ih
  | app _ _ ihf ihx =>
    intro k hm; simp only [eMentions, Bool.or_eq_true] at hm
    rcases hm with hf | hx
    · exact ihf k hf
    · exact ihx k hx
  | lam _ ih => exact ih
  | imp _ _ ihp ihq =>
    intro k hm; simp only [eMentions, Bool.or_eq_true] at hm
    rcases hm with hp | hq
    · exact ihp k hp
    · exact ihq k hq
  | all _ ih => exact ih
  | typeApp _ ih => exact ih
  | typeLam _ ih => exact ih
  | typeAll _ ih => exact ih

theorem deltaExpand_of_normal {defs : Name → Option ETm} {u : ETm}
    (hn : DeltaNormal defs u) : DeltaExpand defs u u := by
  rw [deltaNormal_iff_no_defined] at hn
  induction u with
  | db _ => exact .db
  | atom a =>
    cases a with
    | prim _ => exact .prim
    | named n => exact .namedNone (hn n (by simp [eMentions]))
  | app f x ihf ihx =>
    exact .app (ihf fun k hk => hn k (by simp [eMentions, hk]))
      (ihx fun k hk => hn k (by simp [eMentions, hk]))
  | lam b ih => exact .lam (ih hn)
  | typeApp f _ ih => exact .typeApp (ih hn)
  | typeLam b ih => exact .typeLam (ih hn)
  | unary op _ => exact nomatch op
  | bin op p q ihp ihq =>
    cases op
    exact .imp (ihp fun k hk => hn k (by simp [eMentions, hk]))
      (ihq fun k hk => hn k (by simp [eMentions, hk]))
  | bind op _ b ih => cases op; exact .all (ih hn)
  | tbind op b ih => cases op; exact .typeAll (ih hn)

theorem delta1_deltaExpand_left {defs : Name → Option ETm} {u v d : ETm}
    (h1 : Delta1 defs u v) (hv : DeltaExpand defs v d) : DeltaExpand defs u d := by
  induction h1 generalizing d with
  | unfold hs => exact .namedSome hs hv
  | appL _ ih => cases hv with | app hf hx => exact .app (ih hf) hx
  | appR _ ih => cases hv with | app hf hx => exact .app hf (ih hx)
  | lam _ ih => cases hv with | lam hb => exact .lam (ih hb)
  | impL _ ih => cases hv with | imp hp hq => exact .imp (ih hp) hq
  | impR _ ih => cases hv with | imp hp hq => exact .imp hp (ih hq)
  | all _ ih => cases hv with | all hb => exact .all (ih hb)
  | typeApp _ ih => cases hv with | typeApp hf => exact .typeApp (ih hf)
  | typeLam _ ih => cases hv with | typeLam hb => exact .typeLam (ih hb)
  | typeAll _ ih => cases hv with | typeAll hb => exact .typeAll (ih hb)

theorem delta1_deltaExpand_right {defs : Name → Option ETm} {u v d : ETm}
    (h1 : Delta1 defs u v) (hu : DeltaExpand defs u d) : DeltaExpand defs v d := by
  induction h1 generalizing d with
  | unfold hs =>
    cases hu with
    | namedNone hn => rw [hn] at hs; cases hs
    | namedSome hs2 hb => rw [hs] at hs2; cases hs2; exact hb
  | appL _ ih => cases hu with | app hf hx => exact .app (ih hf) hx
  | appR _ ih => cases hu with | app hf hx => exact .app hf (ih hx)
  | lam _ ih => cases hu with | lam hb => exact .lam (ih hb)
  | impL _ ih => cases hu with | imp hp hq => exact .imp (ih hp) hq
  | impR _ ih => cases hu with | imp hp hq => exact .imp hp (ih hq)
  | all _ ih => cases hu with | all hb => exact .all (ih hb)
  | typeApp _ ih => cases hu with | typeApp hf => exact .typeApp (ih hf)
  | typeLam _ ih => cases hu with | typeLam hb => exact .typeLam (ih hb)
  | typeAll _ ih => cases hu with | typeAll hb => exact .typeAll (ih hb)

/-- **Unconditional characterization of complete δ-expansion**: `DeltaExpand defs u d` holds
if and only if `u` reduces in zero or more `Delta1 defs` steps to a δ-normal form `d`. -/
theorem deltaExpand_iff_deltaStar_normal (defs : Name → Option ETm) (u d : ETm) :
    DeltaExpand defs u d ↔ DeltaStar defs u d ∧ DeltaNormal defs d := by
  constructor
  · intro h; exact ⟨deltaExpand_to_deltaStar h, deltaExpand_normal h⟩
  · rintro ⟨hstar, hnorm⟩
    induction hstar using Relation.ReflTransGen.head_induction_on with
    | refl => exact deltaExpand_of_normal hnorm
    | head hstep _ ih => exact delta1_deltaExpand_left hstep ih

theorem deltaExpand_efv_le {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {u d : ETm} (h : DeltaExpand defs u d) : efv d ≤ efv u := by
  induction h with
  | db | prim | namedNone => exact Nat.le_refl _
  | namedSome hs _ ih =>
    have h0 := (hclosed _ _ hs).1
    dsimp only [efv, pfv, ETm.named] at ih h0 ⊢
    omega
  | app _ _ ihf ihx =>
    simp only [efv, pfv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihf (Nat.le_max_left _ _),
      Nat.le_trans ihx (Nat.le_max_right _ _)⟩
  | lam _ ih => dsimp only [efv, pfv] at ih ⊢; omega
  | imp _ _ ihp ihq =>
    simp only [efv, pfv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihp (Nat.le_max_left _ _),
      Nat.le_trans ihq (Nat.le_max_right _ _)⟩
  | all _ ih => dsimp only [efv, pfv, ETm.all] at ih ⊢; omega
  | typeApp _ ih => simpa only [efv, pfv] using ih
  | typeLam _ ih => simpa only [efv, pfv] using ih
  | typeAll _ ih => simpa only [efv, pfv, ETm.typeAll] using ih

theorem deltaExpand_eftv_le {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {u d : ETm} (h : DeltaExpand defs u d) : eftv d ≤ eftv u := by
  induction h with
  | db | prim | namedNone => exact Nat.le_refl _
  | namedSome hs _ ih =>
    have h0 := (hclosed _ _ hs).2
    simp only [eftv]
    omega
  | app _ _ ihf ihx =>
    simp only [eftv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihf (Nat.le_max_left _ _),
      Nat.le_trans ihx (Nat.le_max_right _ _)⟩
  | lam _ ih => simpa only [eftv] using ih
  | imp _ _ ihp ihq =>
    simp only [eftv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ihp (Nat.le_max_left _ _),
      Nat.le_trans ihq (Nat.le_max_right _ _)⟩
  | all _ ih =>
    simp only [eftv]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  | typeApp _ ih =>
    simp only [eftv]
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  | typeLam _ ih => simp only [eftv]; omega
  | typeAll _ ih => simp only [eftv]; omega

theorem deltaExpand_eshift {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {c k : Nat} {u d : ETm} (h : DeltaExpand defs u d) :
    DeltaExpand defs (eshift c k u) (eshift c k d) := by
  induction h generalizing c with
  | db => simp only [eshift, pshift]; split <;> exact .db
  | prim => exact .prim
  | namedNone hn => exact .namedNone hn
  | @namedSome n b d hs hb _ =>
    have hfv : efv d = 0 := by
      have := deltaExpand_efv_le hclosed hb
      have h0 := (hclosed n b hs).1
      omega
    rw [eshift_efv_noop (u := d) (by omega)]
    exact .namedSome hs hb
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all _ ih => exact .all ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | typeAll _ ih => exact .typeAll ih

theorem deltaExpand_etshift {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {c k : Nat} {u d : ETm} (h : DeltaExpand defs u d) :
    DeltaExpand defs (etshift c k u) (etshift c k d) := by
  induction h generalizing c with
  | db => exact .db
  | prim => exact .prim
  | namedNone hn => exact .namedNone hn
  | @namedSome n b d hs hb _ =>
    have hftv : eftv d = 0 := by
      have := deltaExpand_eftv_le hclosed hb
      have h0 := (hclosed n b hs).2
      omega
    rw [etshift_eftv_noop (u := d) (by omega)]
    exact .namedSome hs hb
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all _ ih => exact .all ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | typeAll _ ih => exact .typeAll ih

theorem deltaExpand_einst {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {d : Nat} {x dx u du : ETm} (hx : DeltaExpand defs x dx) (hu : DeltaExpand defs u du) :
    DeltaExpand defs (einst d x u) (einst d dx du) := by
  induction hu generalizing d x dx with
  | @db i =>
    simp only [einst, pinst]
    split
    · exact .db
    · split
      · exact deltaExpand_eshift hclosed hx
      · exact .db
  | prim => exact .prim
  | namedNone hn => exact .namedNone hn
  | @namedSome n b d' hs hb _ =>
    have hfv : efv d' = 0 := by
      have := deltaExpand_efv_le hclosed hb
      have h0 := (hclosed n b hs).1
      omega
    rw [einst_efv_noop (m := d') (by omega)]
    exact .namedSome hs hb
  | app _ _ ihf ihx => exact .app (ihf hx) (ihx hx)
  | lam _ ih => exact .lam (ih hx)
  | imp _ _ ihp ihq => exact .imp (ihp hx) (ihq hx)
  | all _ ih => exact .all (ih hx)
  | typeApp _ ih => exact .typeApp (ih hx)
  | typeLam _ ih => exact .typeLam (ih (deltaExpand_etshift hclosed hx))
  | typeAll _ ih => exact .typeAll (ih (deltaExpand_etshift hclosed hx))

theorem deltaExpand_etinst {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {d : Nat} {t : Tp} {u du : ETm} (hu : DeltaExpand defs u du) :
    DeltaExpand defs (etinst d t u) (etinst d t du) := by
  induction hu generalizing d t with
  | db => exact .db
  | prim => exact .prim
  | namedNone hn => exact .namedNone hn
  | @namedSome n b d' hs hb _ =>
    have hftv : eftv d' = 0 := by
      have := deltaExpand_eftv_le hclosed hb
      have h0 := (hclosed n b hs).2
      omega
    rw [etinst_eftv_noop (u := d') (by omega)]
    exact .namedSome hs hb
  | app _ _ ihf ihx => exact .app ihf ihx
  | lam _ ih => exact .lam ih
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all _ ih => exact .all ih
  | typeApp _ ih => exact .typeApp ih
  | typeLam _ ih => exact .typeLam ih
  | typeAll _ ih => exact .typeAll ih

theorem deltaExpand_parBeta {defs : Name → Option ETm}
    (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v du dv : ETm} (hpb : EParBeta u v)
    (hu : DeltaExpand defs u du) (hv : DeltaExpand defs v dv) :
    EParBeta du dv := by
  induction hpb generalizing du dv with
  | db => cases hu; cases hv; exact .db
  | atom =>
    have heq := deltaExpand_unique hu hv
    subst heq; exact eParBeta_refl _
  | app _ _ ihf ihx =>
    cases hu with | app huf hux =>
    cases hv with | app hvf hvx =>
      exact .app (ihf huf hvf) (ihx hux hvx)
  | lam _ ih =>
    cases hu with | lam hub =>
    cases hv with | lam hvb =>
      exact .lam (ih hub hvb)
  | typeApp _ ih =>
    cases hu with | typeApp huf =>
    cases hv with | typeApp hvf =>
      exact .typeApp (ih huf hvf)
  | typeLam _ ih =>
    cases hu with | typeLam hub =>
    cases hv with | typeLam hvb =>
      exact .typeLam (ih hub hvb)
  | @unary op _ _ _ _ => exact nomatch op
  | bin _ _ ihp ihq =>
    cases hu with | imp hup huq =>
    cases hv with | imp hvp hvq =>
      exact .bin (ihp hup hvp) (ihq huq hvq)
  | bind _ ih =>
    cases hu with | all hub =>
    cases hv with | all hvb =>
      exact .bind (ih hub hvb)
  | tbind _ ih =>
    cases hu with | typeAll hub =>
    cases hv with | typeAll hvb =>
      exact .tbind (ih hub hvb)
  | @beta b b' x x' _ _ ihb ihx =>
    cases hu with
    | app hlam hux =>
      cases hlam with
      | lam hub =>
        obtain ⟨db', hdb'⟩ := deltaExpand_exists_of_acyclic hacyc b'
        obtain ⟨dx', hdx'⟩ := deltaExpand_exists_of_acyclic hacyc x'
        have hv' := deltaExpand_einst hclosed (d := 0) hdx' hdb'
        have heq := deltaExpand_unique hv hv'
        subst heq
        exact .beta (ihb hub hdb') (ihx hux hdx')
  | @tbeta b b' a _ ihb =>
    cases hu with
    | typeApp htlam =>
      cases htlam with
      | typeLam hub =>
        obtain ⟨db', hdb'⟩ := deltaExpand_exists_of_acyclic hacyc b'
        have hv' := deltaExpand_etinst hclosed (d := 0) (t := a) hdb'
        have heq := deltaExpand_unique hv hv'
        subst heq
        exact .tbeta (ihb hub hdb')

theorem deltaExpand_eta1 {defs : Name → Option ETm} (hclosed : ClosedDefs defs)
    {u v du dv : ETm} (heta : EEta1 u v)
    (hu : DeltaExpand defs u du) (hv : DeltaExpand defs v dv) :
    EEta1 du dv := by
  induction heta generalizing du dv with
  | @eta f =>
    cases hu with
    | lam happ =>
      cases happ with
      | app hsh hdb =>
        cases hdb
        have hsh' := deltaExpand_eshift hclosed (c := 0) (k := 1) hv
        have heq := deltaExpand_unique hsh hsh'
        subst heq
        exact .eta
  | @teta f =>
    cases hu with
    | typeLam htapp =>
      cases htapp with
      | typeApp hsh =>
        have hsh' := deltaExpand_etshift hclosed (c := 0) (k := 1) hv
        have heq := deltaExpand_unique hsh hsh'
        subst heq
        exact .teta
  | appL _ ih =>
    cases hu with | app huf hux =>
    cases hv with | app hvf hvx =>
      have hx := deltaExpand_unique hux hvx
      subst hx
      exact .appL (ih huf hvf)
  | appR _ ih =>
    cases hu with | app huf hux =>
    cases hv with | app hvf hvx =>
      have hf := deltaExpand_unique huf hvf
      subst hf
      exact .appR (ih hux hvx)
  | lam _ ih =>
    cases hu with | lam hub =>
    cases hv with | lam hvb =>
      exact .lam (ih hub hvb)
  | typeApp _ ih =>
    cases hu with | typeApp huf =>
    cases hv with | typeApp hvf =>
      exact .typeApp (ih huf hvf)
  | typeLam _ ih =>
    cases hu with | typeLam hub =>
    cases hv with | typeLam hvb =>
      exact .typeLam (ih hub hvb)
  | @unary op _ _ _ _ => exact nomatch op
  | binL _ ih =>
    cases hu with | imp hup huq =>
    cases hv with | imp hvp hvq =>
      have hq := deltaExpand_unique huq hvq
      subst hq
      exact .binL (ih hup hvp)
  | binR _ ih =>
    cases hu with | imp hup huq =>
    cases hv with | imp hvp hvq =>
      have hp := deltaExpand_unique hup hvp
      subst hp
      exact .binR (ih huq hvq)
  | bind _ ih =>
    cases hu with | all hub =>
    cases hv with | all hvb =>
      exact .bind (ih hub hvb)
  | tbind _ ih =>
    cases hu with | typeAll hub =>
    cases hv with | typeAll hvb =>
      exact .tbind (ih hub hvb)

theorem deltaExpand_eStep {defs : Name → Option ETm}
    (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v du dv : ETm} (hs : EStep u v)
    (hu : DeltaExpand defs u du) (hv : DeltaExpand defs v dv) :
    EStep du dv :=
  hs.elim (fun hpb => Or.inl (deltaExpand_parBeta hclosed hacyc hpb hu hv))
    (fun heta => Or.inr (deltaExpand_eta1 hclosed heta hu hv))

theorem deltaExpand_eConv {defs : Name → Option ETm}
    (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v du dv : ETm} (hc : EConv u v)
    (hu : DeltaExpand defs u du) (hv : DeltaExpand defs v dv) :
    EConv du dv := by
  induction hc generalizing du dv with
  | refl =>
    have heq := deltaExpand_unique hu hv
    subst heq; exact .refl
  | step hs => exact .step (deltaExpand_eStep hclosed hacyc hs hu hv)
  | symm _ ih => exact .symm (ih hv hu)
  | @trans a b c _ _ ih1 ih2 =>
    obtain ⟨db, hdb⟩ := deltaExpand_exists_of_acyclic hacyc b
    exact .trans (ih1 hu hdb) (ih2 hdb hv)

/-- **Core Projection Theorem**: under any closed, acyclic plain definition map
`defs : Name → Option ETm`, full βηδ-conversion `BetaEtaDeltaConv defs u v` holds
if and only if their complete δ-expansions `du` and `dv` are βη-convertible (`EConv du dv`). -/
theorem betaEtaDeltaConv_iff_eConv_deltaExpand
    {defs : Name → Option ETm} (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v du dv : ETm} (hu : DeltaExpand defs u du) (hv : DeltaExpand defs v dv) :
    BetaEtaDeltaConv defs u v ↔ EConv du dv := by
  constructor
  · intro h
    induction h generalizing du dv with
    | ofEConv he => exact deltaExpand_eConv hclosed hacyc he hu hv
    | delta hd =>
      have hv' := delta1_deltaExpand_right hd hu
      have heq := deltaExpand_unique hv' hv
      subst heq
      exact .refl
    | symm _ ih => exact .symm (ih hv hu)
    | @trans a b c _ _ ih1 ih2 =>
      obtain ⟨db, hdb⟩ := deltaExpand_exists_of_acyclic hacyc b
      exact .trans (ih1 hu hdb) (ih2 hdb hv)
  · intro he
    exact .trans (.ofDeltaStar (deltaExpand_to_deltaStar hu))
      (.trans (.ofEConv he) (.symm (.ofDeltaStar (deltaExpand_to_deltaStar hv))))

/-- **Church-Rosser Property for `BetaEtaDeltaConv`**: any two βηδ-convertible terms under a
closed, acyclic plain definition map join to a common reduct via `EStep ∨ Delta1 defs`. -/
theorem betaEtaDeltaConv_church_rosser
    {defs : Name → Option ETm} (hclosed : ClosedDefs defs) (hacyc : AcyclicDefs defs)
    {u v : ETm} (h : BetaEtaDeltaConv defs u v) :
    ∃ w, Relation.ReflTransGen (fun x y => EStep x y ∨ Delta1 defs x y) u w ∧
         Relation.ReflTransGen (fun x y => EStep x y ∨ Delta1 defs x y) v w := by
  obtain ⟨du, hdu⟩ := deltaExpand_exists_of_acyclic hacyc u
  obtain ⟨dv, hdv⟩ := deltaExpand_exists_of_acyclic hacyc v
  have hec : EConv du dv := (betaEtaDeltaConv_iff_eConv_deltaExpand hclosed hacyc hdu hdv).mp h
  obtain ⟨w, hwu, hwv⟩ := eConv_church_rosser hec
  have liftDelta : ∀ {a b}, DeltaStar defs a b →
      Relation.ReflTransGen (fun x y => EStep x y ∨ Delta1 defs x y) a b := by
    intro a b hs
    induction hs with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (Or.inr hstep)
  have liftE : ∀ {a b}, Relation.ReflTransGen EStep a b →
      Relation.ReflTransGen (fun x y => EStep x y ∨ Delta1 defs x y) a b := by
    intro a b hs
    induction hs with
    | refl => exact .refl
    | tail _ hstep ih => exact .tail ih (Or.inl hstep)
  exact ⟨w, (liftDelta (deltaExpand_to_deltaStar hdu)).trans (liftE hwu),
            (liftDelta (deltaExpand_to_deltaStar hdv)).trans (liftE hwv)⟩

/-! ## Section 4: Agreement with `TmDeltaTT` -/

/-- Plain definition function extracted from a `TermTrie` (no tries, lists, or lookups in the
resulting `Name → Option ETm` interface). -/
def defsOfTermTrie (tt : TermTrie) : Name → Option ETm :=
  fun n => match ttGetFn tt n with
    | .defn _ b => some (erase b)
    | _ => none

/-- Raw `Tm`-valued plain definition function extracted from a `TermTrie`. -/
def tmDefsOfTermTrie (tt : TermTrie) : Name → Option Tm :=
  fun n => match ttGetFn tt n with
    | .defn _ b => some b
    | _ => none

theorem defsOfTm_tmDefsOfTermTrie (tt : TermTrie) :
    defsOfTm (tmDefsOfTermTrie tt) = defsOfTermTrie tt := by
  funext n
  unfold defsOfTm tmDefsOfTermTrie defsOfTermTrie
  cases ttGetFn tt n <;> rfl

theorem closedDefs_of_closedProtDefs {tt : TermTrie} (hclosed : ClosedProtDefs tt) :
    ClosedDefs (defsOfTermTrie tt) := by
  intro n b hb
  unfold defsOfTermTrie at hb
  cases hget : ttGetFn tt n with
  | absent => rw [hget] at hb; cases hb
  | param _ => rw [hget] at hb; cases hb
  | defn a body =>
    rw [hget] at hb
    cases hb
    obtain ⟨hfv, hftv, _⟩ := hclosed n a body hget
    refine ⟨by simpa [efv_erase] using hfv, ?_⟩
    have := eftv_erase_le body
    omega

theorem acyclicDefs_of_defAcyclic {tt : TermTrie} (hacyc : DefAcyclic tt) :
    AcyclicDefs (defsOfTermTrie tt) := by
  intro n
  induction hacyc n with
  | intro n _ ih =>
    refine Acc.intro n ?_
    intro m ⟨b, hb, hment⟩
    unfold defsOfTermTrie at hb
    cases hget : ttGetFn tt n with
    | absent => rw [hget] at hb; cases hb
    | param _ => rw [hget] at hb; cases hb
    | defn a body =>
      rw [hget] at hb
      cases hb
      rw [eMentions_erase] at hment
      exact ih m ⟨a, body, hget, hment⟩

private theorem tmDefRankLt_of_mentions {tt : TermTrie} {bound : Nat} {t : Tm}
    (h : tmDefRankLt tt bound t) {m : Name} (hm : tmMentions m t = true)
    {rk : UNat} {a : Tp} {b : Tm} (hget : ttGetRankedFn tt m = .defn rk a b) :
    rk.toNat < bound := by
  induction t with
  | db _ | prim _ => cases hm
  | named n =>
    simp only [tmMentions, beq_iff_eq] at hm; subst hm
    exact h rk a b hget
  | app f x ihf ihx =>
    simp only [tmMentions, Bool.or_eq_true] at hm
    rcases hm with hf | hx
    · exact ihf h.1 hf
    · exact ihx h.2 hx
  | lam _ _ ih | all _ _ ih | typeApp _ _ ih | typeLam _ ih | typeAll _ ih => exact ih h hm
  | imp p q ihp ihq =>
    simp only [tmMentions, Bool.or_eq_true] at hm
    rcases hm with hp | hq
    · exact ihp h.1 hp
    · exact ihq h.2 hq

theorem defAcyclic_of_rankedAcyclic {tt : TermTrie} (hacyc : RankedAcyclic tt) :
    DefAcyclic tt := by
  let rankOf : Name → Nat := fun n =>
    match ttGetRankedFn tt n with
    | .defn rk _ _ => rk.toNat
    | _ => 0
  have haux : ∀ k : Nat, ∀ n : Name, rankOf n < k → Acc (DefDepends tt) n := by
    intro k
    induction k with
    | zero => intro n h; omega
    | succ k ih =>
      intro n hlt
      refine Acc.intro n ?_
      intro m ⟨a, b, hget, hment⟩
      obtain ⟨rk, hrk⟩ := ttGetFn_def_imp_ttGetRankedFn hget
      have hrankN : rankOf n = rk.toNat := by simp [rankOf, hrk]
      cases hgetM : ttGetFn tt m with
      | absent =>
        exact Acc.intro m (fun _ ⟨_, _, hm, _⟩ => by rw [hgetM] at hm; cases hm)
      | param _ =>
        exact Acc.intro m (fun _ ⟨_, _, hm, _⟩ => by rw [hgetM] at hm; cases hm)
      | defn am bm =>
        obtain ⟨rkm, hrkm⟩ := ttGetFn_def_imp_ttGetRankedFn hgetM
        have hltm : rkm.toNat < rk.toNat :=
          tmDefRankLt_of_mentions (hacyc n rk a b hrk) hment hrkm
        have hrankM : rankOf m = rkm.toNat := by simp [rankOf, hrkm]
        exact ih m (by omega)
  intro n
  exact haux (rankOf n + 1) n (Nat.lt_succ_self _)

theorem acyclicDefs_of_rankedAcyclic {tt : TermTrie} (hacyc : RankedAcyclic tt) :
    AcyclicDefs (defsOfTermTrie tt) :=
  acyclicDefs_of_defAcyclic (defAcyclic_of_rankedAcyclic hacyc)

mutual
  /-- Every `TmDeltaTT tt m d` derivation directly produces a complete plain-function δ-expansion
  `DeltaExpand (defsOfTermTrie tt) (erase m) (erase d)`. -/
  theorem tmDeltaTT_to_deltaExpand {tt : TermTrie} : ∀ {m d : Tm},
      TmDeltaTT tt m d → DeltaExpand (defsOfTermTrie tt) (erase m) (erase d)
    | _, _, .db => .db
    | _, _, .named hg hd => deltaTTNamed_to_deltaExpand (ttGet_iff.mp hg) hd
    | _, _, .prim => .prim
    | _, _, .app hf hx => .app (tmDeltaTT_to_deltaExpand hf) (tmDeltaTT_to_deltaExpand hx)
    | _, _, .lam hb => .lam (tmDeltaTT_to_deltaExpand hb)
    | _, _, .imp hp hq => .imp (tmDeltaTT_to_deltaExpand hp) (tmDeltaTT_to_deltaExpand hq)
    | _, _, .all hb => .all (tmDeltaTT_to_deltaExpand hb)
    | _, _, .typeApp hf => .typeApp (tmDeltaTT_to_deltaExpand hf)
    | _, _, .typeLam hb => .typeLam (tmDeltaTT_to_deltaExpand hb)
    | _, _, .typeAll hb => .typeAll (tmDeltaTT_to_deltaExpand hb)

  theorem deltaTTNamed_to_deltaExpand {tt : TermTrie} : ∀ {n : Name} {e : TermEntry} {d : Tm},
      e = ttGetFn tt n → DeltaTTNamed tt n e d →
      DeltaExpand (defsOfTermTrie tt) (.named n) (erase d)
    | n, _, _, he, .unfold hb =>
      .namedSome (by simp [defsOfTermTrie, ← he]) (tmDeltaTT_to_deltaExpand hb)
    | n, _, _, he, .param =>
      .namedNone (by simp [defsOfTermTrie, ← he])
    | n, _, _, he, .absent =>
      .namedNone (by simp [defsOfTermTrie, ← he])
end

/-- **Agreement with `TmDeltaTT` (pure δ-reduction direction)**: every `TmDeltaTT tt m d` yields
a multi-step `Delta1` reduction to a δ-normal form (no assumptions needed). -/
theorem tmDeltaTT_to_deltaStar_normal {tt : TermTrie} {m d : Tm} (hd : TmDeltaTT tt m d) :
    DeltaStar (defsOfTermTrie tt) (erase m) (erase d) ∧
    DeltaNormal (defsOfTermTrie tt) (erase d) :=
  (deltaExpand_iff_deltaStar_normal (defsOfTermTrie tt) (erase m) (erase d)).mp
    (tmDeltaTT_to_deltaExpand hd)

/-- **Exact Agreement with `TmDeltaTT` (pure δ-normalization bi-implication)**:
under any `DefAcyclic tt`, an erased term `u` is a `Delta1`-normal form of `erase m` if and only
if `u = erase d` for the `TmDeltaTT tt m d` expansion. -/
theorem deltaStar_normal_iff_tmDeltaTT {tt : TermTrie} (hacyc : DefAcyclic tt) (m : Tm) (u : ETm) :
    (DeltaStar (defsOfTermTrie tt) (erase m) u ∧ DeltaNormal (defsOfTermTrie tt) u) ↔
    ∃ d, TmDeltaTT tt m d ∧ u = erase d := by
  constructor
  · intro h
    have hexp := (deltaExpand_iff_deltaStar_normal (defsOfTermTrie tt) (erase m) u).mpr h
    obtain ⟨d, hd⟩ := tmDeltaTT_exists_of_defAcyclic hacyc m
    have heq := deltaExpand_unique hexp (tmDeltaTT_to_deltaExpand hd)
    exact ⟨d, hd, heq⟩
  · rintro ⟨d, hd, rfl⟩
    exact tmDeltaTT_to_deltaStar_normal hd

/-- **Headline Agreement 1 (with `TmDeltaTT` + `EConv`)**:
for any closed, `DefAcyclic` `TermTrie`, plain-function βηδ-conversion `BetaEtaDeltaConv` agrees
exactly with `EConv` on the `TmDeltaTT` expansions. -/
theorem betaEtaDeltaConv_iff_eConv_tmDeltaTT
    {tt : TermTrie} (hclosed : ClosedProtDefs tt) (hacyc : DefAcyclic tt)
    {a b da db : Tm} (hda : TmDeltaTT tt a da) (hdb : TmDeltaTT tt b db) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) ↔
      EConv (erase da) (erase db) :=
  betaEtaDeltaConv_iff_eConv_deltaExpand
    (closedDefs_of_closedProtDefs hclosed)
    (acyclicDefs_of_defAcyclic hacyc)
    (tmDeltaTT_to_deltaExpand hda)
    (tmDeltaTT_to_deltaExpand hdb)

/-- **Agreement with `TmNormTT`**: on `tmBindClosed` terms with `TmNormTT` normal forms `xa, xb`
satisfying `isTAppNoLam` in a closed `DefAcyclic` `TermTrie`, `BetaEtaDeltaConv` holds iff
`erase xa = erase xb`. -/
theorem betaEtaDeltaConv_iff_tmNormTT_erase_eq
    {tt : TermTrie} (hclosed : ClosedProtDefs tt) (hacyc : DefAcyclic tt)
    {a b xa xb : Tm} (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hna : TmNormTT tt a xa) (hnb : TmNormTT tt b xb)
    (hta : isTAppNoLam xa = true) (htb : isTAppNoLam xb = true) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) ↔ erase xa = erase xb := by
  cases hna with
  | mk hda hnfa =>
    cases hnb with
    | mk hdb hnfb =>
      rw [betaEtaDeltaConv_iff_eConv_tmDeltaTT hclosed hacyc hda hdb]
      have hpa' := tmDeltaTT_bindClosed hclosed hda hpa
      have hpb' := tmDeltaTT_bindClosed hclosed hdb hpb
      have hpropA := tmNf_props hnfa hpa'
      have hpropB := tmNf_props hnfb hpb'
      have ha_star : EConv (erase _) (erase xa) := eConv_of_star hpropA.2.2.2
      have hb_star : EConv (erase _) (erase xb) := eConv_of_star hpropB.2.2.2
      constructor
      · intro hec
        have hnf_conv : EConv (erase xa) (erase xb) := .trans (.symm ha_star) (.trans hec hb_star)
        exact eConv_normal_eq hnf_conv
          (isENormal_of_betaNormal_etaFree_tAppNoLam hpropA.2.1 hpropA.2.2.1 hta)
          (isENormal_of_betaNormal_etaFree_tAppNoLam hpropB.2.1 hpropB.2.2.1 htb)
      · intro heq
        rw [← heq] at hb_star
        exact .trans ha_star (.symm hb_star)

/-! ## Section 5: Agreement with `ConvLazy` -/

/-- **Soundness of `ConvLazy` into `BetaEtaDeltaConv` (untyped, `DefAcyclic`)**:
whenever `conv.lazy` returns `bool.t` on `tmBindClosed` terms in a closed, `DefAcyclic` `TermTrie`,
they are related by plain-function βηδ-conversion `BetaEtaDeltaConv (defsOfTermTrie tt)`. -/
theorem convLazy_sound_betaEtaDeltaConv
    {tt : TermTrie} (hclosed : ClosedProtDefs tt) (hacyc : DefAcyclic tt)
    {a b : Tm} (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hconv : ConvLazy tt a b .t) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) := by
  obtain ⟨da, hda⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
  obtain ⟨db, hdb⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
  have hec : EConv (erase da) (erase db) :=
    convLazy_econv hclosed hconv rfl hpa hpb hda hdb
  exact (betaEtaDeltaConv_iff_eConv_tmDeltaTT hclosed hacyc hda hdb).mpr hec

/-- **No False Negatives (`DefAcyclic`)**: whenever `conv.lazy` returns `bool.f` on a same-typed
pair (or generalized proposition pair) in a `WellTypedEnv` + `DefAcyclic` theory, they are NOT
related by `BetaEtaDeltaConv (defsOfTermTrie env.tt)`. -/
theorem convLazy_false_not_betaEtaDeltaConv
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : DefAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (htp : SameTypedPair env ts a b)
    (hconv : ConvLazy env.tt a b .f) :
    ¬ BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  intro hbed
  obtain ⟨da, hda⟩ := tmDeltaTT_exists_of_defAcyclic hacyc a
  obtain ⟨db, hdb⟩ := tmDeltaTT_exists_of_defAcyclic hacyc b
  have hec : EConv (erase da) (erase db) :=
    (betaEtaDeltaConv_iff_eConv_tmDeltaTT henv.closedProtDefs hacyc hda hdb).mp hbed
  exact convLazy_false_not_econv henv hconv rfl hpa hpb htp hda hdb hec

/-- **Headline Agreement 2 (Exact Equivalence with `ConvLazy` on Plain Typed Terms)**:
on well-typed `tmBindClosed` terms of the same type in a `WellTypedEnv` + `RankedAcyclic` theory,
`ConvLazy env.tt a b .t` holds if and only if `BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`. -/
theorem convLazy_iff_betaEtaDeltaConv_plain
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    ConvLazy env.tt a b .t ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  have hdacyc := defAcyclic_of_rankedAcyclic hacyc
  constructor
  · exact convLazy_sound_betaEtaDeltaConv henv.closedProtDefs hdacyc hpa hpb
  · intro hbed
    obtain ⟨r, hr⟩ := convLazy_total_plain henv hacyc hpa hpb hia hib
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hdacyc hpa hpb (.plain hia hib) hr hbed)

/-- **Headline Agreement 3 (Exact Equivalence with `ConvLazy` on Generalized Propositions)**:
on `tmBindClosed` generalized propositions (including outer `typeAll`) in a `WellTypedEnv` +
`RankedAcyclic` theory, `ConvLazy env.tt a b .t` holds if and only if
`BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b)`. -/
theorem convLazy_iff_betaEtaDeltaConv_genProp
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    ConvLazy env.tt a b .t ↔
      BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) := by
  have hdacyc := defAcyclic_of_rankedAcyclic hacyc
  constructor
  · exact convLazy_sound_betaEtaDeltaConv henv.closedProtDefs hdacyc hpa hpb
  · intro hbed
    obtain ⟨r, hr⟩ := convLazy_total_genProp henv hacyc hpa hpb hga hgb
    cases r with
    | t => exact hr
    | f =>
      exact False.elim
        (convLazy_false_not_betaEtaDeltaConv henv hdacyc hpa hpb (.genProp hga hgb) hr hbed)

/-- Convenience corollary for `TmInferEnv` + `tmProt` (matching `TmBetaEtaDeltaConv`). -/
theorem convLazy_iff_tmBetaEtaDeltaConv
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm} {ty : Tp}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmInferEnv env d ts a ty) (hib : TmInferEnv env d ts b ty) :
    ConvLazy env.tt a b .t ↔ TmBetaEtaDeltaConv (tmDefsOfTermTrie env.tt) a b := by
  unfold TmBetaEtaDeltaConv
  rw [defsOfTm_tmDefsOfTermTrie]
  exact convLazy_iff_betaEtaDeltaConv_plain henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmPlainInfer_of_inferEnv hia) (tmPlainInfer_of_inferEnv hib)

/-- Convenience corollary for `TmIsPropEnv` + `tmProt` (matching `TmBetaEtaDeltaConv`). -/
theorem convLazy_iff_tmBetaEtaDeltaConv_prop
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {d : UNat} {ts : TpList} {a b : Tm}
    (hpa : tmProt a = true) (hpb : tmProt b = true)
    (hia : TmIsPropEnv env d ts a) (hib : TmIsPropEnv env d ts b) :
    ConvLazy env.tt a b .t ↔ TmBetaEtaDeltaConv (tmDefsOfTermTrie env.tt) a b := by
  unfold TmBetaEtaDeltaConv
  rw [defsOfTm_tmDefsOfTermTrie]
  exact convLazy_iff_betaEtaDeltaConv_genProp henv hacyc
    (tmBindClosed_of_prot hpa) (tmBindClosed_of_prot hpb)
    (tmGenProp_of_isPropEnv hia) (tmGenProp_of_isPropEnv hib)

/-- **Exact Agreement with `TmNormTT` on Plain Typed Terms** (no `isTAppNoLam` premise):
two same-type `tmBindClosed` terms in a plain context are `BetaEtaDeltaConv`-convertible iff
they have the exact same full βηδ normal form under `TmNormTT`. -/
theorem betaEtaDeltaConv_iff_normEq_plain
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm} {ty : Tp}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hia : TmPlainInfer env ts a ty) (hib : TmPlainInfer env ts b ty) :
    BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) ↔
      ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x :=
  (convLazy_iff_betaEtaDeltaConv_plain henv hacyc hpa hpb hia hib).symm.trans
    (convLazy_iff_normEq_plain henv hacyc hctx hpa hpb hia hib)

/-- **Exact Agreement with `TmNormTT` on Generalized Propositions**:
two `tmBindClosed` generalized propositions in a plain context are `BetaEtaDeltaConv`-convertible
iff they have the exact same full βηδ normal form under `TmNormTT`. -/
theorem betaEtaDeltaConv_iff_normEq_genProp
    {env : TermEnv} (henv : WellTypedEnv env) (hacyc : RankedAcyclic env.tt)
    {ts : TpList} (hctx : PlainCtx ts) {a b : Tm}
    (hpa : tmBindClosed a = true) (hpb : tmBindClosed b = true)
    (hga : TmGenProp env ts a) (hgb : TmGenProp env ts b) :
    BetaEtaDeltaConv (defsOfTermTrie env.tt) (erase a) (erase b) ↔
      ∃ x, TmNormTT env.tt a x ∧ TmNormTT env.tt b x :=
  (convLazy_iff_betaEtaDeltaConv_genProp henv hacyc hpa hpb hga hgb).symm.trans
    (convLazy_iff_normEq_genProp henv hacyc hctx hpa hpb hga hgb)

/-! ## Section 6: Positive and Negative Controls -/

section Controls

def nmP : Name := .o .nil
def nmQ : Name := .i .nil
def nmId : Name := .o (.o .nil)
def nmEtaId : Name := .i (.o .nil)

/-- Plain function `Name → Option ETm` with two chained definitions:
`nmId ↦ λx. x` and `nmEtaId ↦ λf. λx. nmId (f x)`. -/
def plainDefs : Name → Option ETm
  | .o (.o .nil) => some (.lam (.db 0))
  | .i (.o .nil) => some (.lam (.lam (.app (ETm.named nmId) (.app (.db 1) (.db 0)))))
  | _ => none

/-- **Positive Control 1 (Combined δ + β + η over a plain `Name → Option ETm` function)**:
`nmEtaId` unfolds to `λf. λx. nmId (f x)`, unfolds `nmId` to `λy. y`, β-reduces `nmId (f x) → f x`,
and η-reduces `λx. f x → f`, yielding `λf. f` (i.e., `BetaEtaDeltaConv plainDefs (.named nmEtaId) (.named nmId)`). -/
theorem pos_plain_delta_beta_eta :
    BetaEtaDeltaConv plainDefs (ETm.named nmEtaId) (ETm.named nmId) := by
  have h1 : BetaEtaDeltaConv plainDefs (ETm.named nmEtaId)
      (.lam (.lam (.app (ETm.named nmId) (.app (.db 1) (.db 0))))) :=
    .unfold (by rfl)
  have h2 : BetaEtaDeltaConv plainDefs
      (.app (ETm.named nmId) (.app (.db 1) (.db 0)))
      (.app (.lam (.db 0)) (.app (.db 1) (.db 0))) :=
    .appL (.unfold (by rfl))
  have h3 : BetaEtaDeltaConv plainDefs
      (.app (.lam (.db 0)) (.app (.db 1) (.db 0)))
      (.app (.db 1) (.db 0)) := by
    simpa [einst, pinst, eshift, pshift] using
      (BetaEtaDeltaConv.beta (defs := plainDefs) (.db 0) (.app (.db 1) (.db 0)))
  have h4 : BetaEtaDeltaConv plainDefs
      (.lam (.app (.db 1) (.db 0))) (.db 0) := by
    simpa [eshift, pshift] using (BetaEtaDeltaConv.eta (defs := plainDefs) (.db 0))
  have h5 : BetaEtaDeltaConv plainDefs
      (.lam (.lam (.app (ETm.named nmId) (.app (.db 1) (.db 0)))))
      (.lam (.db 0)) :=
    .lam (.trans (.lam (.trans h2 h3)) h4)
  exact .trans h1 (.trans h5 (.symm (.unfold (by rfl))))

/-- **Positive Control 2 (Agreement with `TmDeltaTT` and `ConvLazy`)**:
in a `TermTrie` with `nmP : prop` (parameter) and `nmId := λx:prop. x`, `ConvLazy`, `TmDeltaTT`,
and `BetaEtaDeltaConv (defsOfTermTrie tt)` all agree that `nmId nmP ≡ nmP`. -/
theorem pos_agrees_with_tmDeltaTT_and_convLazy :
    let tt := ttPutFn (ttPutFn .nil nmP (.param .prop) .z)
                nmId (.defn (.arr .prop .prop) (.lam .prop (.db .z))) (.s .z)
    let lhs : Tm := .app (.named nmId) (.named nmP)
    let rhs : Tm := .named nmP
    TmDeltaTT tt lhs (.app (.lam .prop (.db .z)) (.named nmP)) ∧
    TmDeltaTT tt rhs rhs ∧
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase lhs) (erase rhs) ∧
    ConvLazy tt lhs rhs .t := by
  intro tt lhs rhs
  have hne : nmId ≠ nmP := by decide
  have hgetP : ttGetFn tt nmP = .param .prop := by
    simp [tt, ttGetFn_ttPutFn_ne _ hne, ttGetFn_ttPutFn_eq]
  have hgetId : ttGetFn tt nmId = .defn (.arr .prop .prop) (.lam .prop (.db .z)) := by
    simp [tt, ttGetFn_ttPutFn_eq]
  have hdP : TmDeltaTT tt (.named nmP) (.named nmP) :=
    .named (ttGet_iff.mpr hgetP.symm) .param
  have hdId : TmDeltaTT tt (.named nmId) (.lam .prop (.db .z)) :=
    .named (ttGet_iff.mpr hgetId.symm) (.unfold (.lam .db))
  have hdLhs : TmDeltaTT tt lhs (.app (.lam .prop (.db .z)) (.named nmP)) := .app hdId hdP
  have hbed : BetaEtaDeltaConv (defsOfTermTrie tt) (erase lhs) (erase rhs) := by
    have hu : BetaEtaDeltaConv (defsOfTermTrie tt)
        (.app (ETm.named nmId) (ETm.named nmP))
        (.app (.lam (.db 0)) (ETm.named nmP)) :=
      .appL (.unfold (by simp [defsOfTermTrie, hgetId, erase, UNat.toNat_z]))
    have hb : BetaEtaDeltaConv (defsOfTermTrie tt)
        (.app (.lam (.db 0)) (ETm.named nmP)) (ETm.named nmP) := by
      simpa [einst, pinst, eshift, pshift] using
        (BetaEtaDeltaConv.beta (defs := defsOfTermTrie tt) (.db 0) (ETm.named nmP))
    exact .trans hu hb
  have hcl : ConvLazy tt lhs rhs .t := by
    refine .mk (tmEq_iff.mpr (by decide)) (.ne (.mk (.app .named)) (.mk .named) .named .named ?_)
    refine .neuNeu (.mk (tmEq_iff.mpr (by decide))
      (.f (ia := .defn (.s .z) (.arr .prop .prop) (.lam .prop (.db .z))) (ib := .param .prop) ?_ ?_ ?_))
    · exact .named (ttGetRanked_iff.mpr (by simp [tt, ttGetRankedFn_ttPutFn_eq, ttEntryRankedFn]))
    · exact .named (ttGetRanked_iff.mpr (by
        simp [tt, ttGetRankedFn_ttPutFn_ne _ hne, ttGetRankedFn_ttPutFn_eq, ttEntryRankedFn]))
    · exact .dp (.lamBeta (tmInst_iff.mpr rfl) .named) .named
        (.neuNeu (.mk (tmEq_iff.mpr rfl) (.t (.mk (spEq_iff.mpr rfl) .eq) .t)))
  exact ⟨hdLhs, hdP, hbed, hcl⟩

/-- **Negative Control 1 (Distinct undefined parameters are NOT βηδ-convertible)**:
`nmP` and `nmQ` are not convertible under `plainDefs`. -/
theorem neg_distinct_params_not_conv :
    ¬ BetaEtaDeltaConv plainDefs (ETm.named nmP) (ETm.named nmQ) := by
  have hclosed : ClosedDefs plainDefs := by
    intro n b hb
    cases n with
    | nil => simp [plainDefs] at hb
    | o n1 =>
      cases n1 with
      | nil => simp [plainDefs] at hb
      | o n2 =>
        cases n2 with
        | nil => simp [plainDefs] at hb; subst hb; decide
        | _ => simp [plainDefs] at hb
      | i _ => simp [plainDefs] at hb
    | i n1 =>
      cases n1 with
      | nil => simp [plainDefs] at hb
      | o n2 =>
        cases n2 with
        | nil => simp [plainDefs] at hb; subst hb; decide
        | _ => simp [plainDefs] at hb
      | i _ => simp [plainDefs] at hb
  have hacyc : AcyclicDefs plainDefs := by
    have hacc_id : Acc (DefEdge plainDefs) nmId := by
      refine Acc.intro nmId (fun m ⟨b, hb, hm⟩ => ?_)
      simp [nmId, plainDefs] at hb; subst hb; simp [eMentions] at hm
    intro n
    cases n with
    | nil => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
    | o n1 =>
      cases n1 with
      | nil => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
      | o n2 =>
        cases n2 with
        | nil => exact hacc_id
        | _ => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
      | i _ => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
    | i n1 =>
      cases n1 with
      | nil => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
      | o n2 =>
        cases n2 with
        | nil =>
          refine Acc.intro _ (fun m ⟨b, hb, hm⟩ => ?_)
          simp [plainDefs] at hb; subst hb
          simp only [eMentions, Bool.or_false, beq_iff_eq] at hm
          subst hm; exact hacc_id
        | _ => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
      | i _ => exact Acc.intro _ (fun _ ⟨_, hb, _⟩ => by simp [plainDefs] at hb)
  intro hconv
  have hp : DeltaExpand plainDefs (ETm.named nmP) (ETm.named nmP) := .namedNone rfl
  have hq : DeltaExpand plainDefs (ETm.named nmQ) (ETm.named nmQ) := .namedNone rfl
  have hec : EConv (ETm.named nmP) (ETm.named nmQ) :=
    (betaEtaDeltaConv_iff_eConv_deltaExpand hclosed hacyc hp hq).mp hconv
  have hnp : IsENormal (ETm.named nmP) := fun _ hs => by
    rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  have hnq : IsENormal (ETm.named nmQ) := fun _ hs => by
    rcases hs with hpb | heta
    · cases hpb; rfl
    · cases heta
  have heq := eConv_normal_eq hec hnp hnq
  cases heq

/-- **Negative Control 2 (Ill-typed annotation mismatch — why same-type matters for `ConvLazy`)**:
`λ(x:prop). x` and `λ(x:base 0). x` have equal erasures (hence are `BetaEtaDeltaConv`-related on
`ETm`), whereas `ConvLazy` returns `bool.f` because `TpEq .prop (.base .z) .f`. -/
theorem neg_illTyped_annotation_mismatch :
    let t1 : Tm := .lam .prop (.db .z)
    let t2 : Tm := .lam (.base .z) (.db .z)
    BetaEtaDeltaConv (defsOfTermTrie .nil) (erase t1) (erase t2) ∧
    ConvLazy .nil t1 t2 .f := by
  refine ⟨.refl, ?_⟩
  exact .mk (tmEq_iff.mpr (by decide))
    (.ne (.mk .lamNil) (.mk .lamNil) .lam .lam (.lamLam (tpEq_iff.mpr (by decide)) .f))

end Controls

/-! ## Section 7: Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms deltaNormal_iff_no_defined
#print axioms betaEtaDeltaConv_iff_eqvGen
#print axioms deltaExpand_iff_deltaStar_normal
#print axioms betaEtaDeltaConv_iff_eConv_deltaExpand
#print axioms betaEtaDeltaConv_church_rosser
#print axioms tmDeltaTT_to_deltaExpand
#print axioms tmDeltaTT_to_deltaStar_normal
#print axioms deltaStar_normal_iff_tmDeltaTT
#print axioms betaEtaDeltaConv_iff_eConv_tmDeltaTT
#print axioms betaEtaDeltaConv_iff_tmNormTT_erase_eq
#print axioms convLazy_sound_betaEtaDeltaConv
#print axioms convLazy_false_not_betaEtaDeltaConv
#print axioms convLazy_iff_betaEtaDeltaConv_plain
#print axioms convLazy_iff_betaEtaDeltaConv_genProp
#print axioms convLazy_iff_tmBetaEtaDeltaConv
#print axioms convLazy_iff_tmBetaEtaDeltaConv_prop
#print axioms betaEtaDeltaConv_iff_normEq_plain
#print axioms betaEtaDeltaConv_iff_normEq_genProp
#print axioms pos_plain_delta_beta_eta
#print axioms pos_agrees_with_tmDeltaTT_and_convLazy
#print axioms neg_distinct_params_not_conv
#print axioms neg_illTyped_annotation_mismatch

end Mettapedia.Languages.Megalodon.PlainConversion

