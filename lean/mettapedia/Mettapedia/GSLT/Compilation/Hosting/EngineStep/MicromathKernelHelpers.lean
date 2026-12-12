module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.Languages.Micromath.InstructionSemantics
public import Mettapedia.Languages.Micromath.Checking
import Batteries.Data.UInt

/-!
# Total Translation and Semantic Helpers for `MicromathKernel.tcalc`

Provides the kernel-verified infrastructure connecting `TCalcSpec.Term` representations
and `MicromathKernel.tcalc` derivations to `Mettapedia.Languages.Micromath` (`Kernel`,
`ModelExtension`, `InstructionSemantics`, `Checking`):

* **Injective slot-key encoding (`encTermNat`, `encTermNat_inj`)** mapping arbitrary
  `TCalcSpec.Term` slot identifiers (including immediate integers and symbols) injectively
  into `Nat`, with computable decidable equality `decEqTTerm` and boolean equality `termEqB`.
* **Strict bijection for canonical unbounded LSB-first binary naturals** (`ofBinNat`,
  `toCanonBinPos?`, `toCanonBin?`, `CanonBinPos`, `CanonBin`), rejecting non-canonical
  trailing zeros such as `(b0 bz)`, together with successor and strict/non-strict ordering
  bridges.
* **Single total translation** for claims (`toClaim?`, `ofClaim`, `CanonClaim`), snapshot
  v4 semantic roles (`SnapRoles`, `toRoles?`, `ofRoles`, `CanonRoles`, `SnapRoles.Valid`),
  verdicts (`Verdict`, `toVerdict?`, `ofVerdict`), and proof-stream inferences
  (`toInference?`).
* **Finite slot association bridge (`SlotAssoc`, `toSlotFn`)** translating transactional
  mutable `(slot-val $s $c)` maps into total `Nat → Claim` tables defaulting unset slots
  to `projectionFirst 0 0 = ⟨0, 0, 0, 0⟩`, matching `Function.update` exactly on overwrites.
* **Model-theoretic and static-certificate bridges** connecting `InstructionSemantics`
  runs to uniform validity, bounded pointwise snapshots, inconsistency (`Subsingleton D`),
  conservative proof truth (`∀ a b, base tr a b = base ch a b`), countermodel disproof
  (`∃ g h, ∀ a b, base fa a b = base ch (g a b) (h a b)`), semantic disjointness of
  verdicts, and `Checking.Certificate` extraction for definition-free runs.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelHelpers

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.Languages.Micromath
open Mettapedia.Languages.Micromath.ModelExtension
open Mettapedia.Languages.Micromath.InstructionSemantics

abbrev TTerm := TCalcSpec.Term

/-! ## Elementary injective encoding of `TTerm` into `Nat` -/

/-- Triangular number `n * (n + 1) / 2`. -/
def tri (n : Nat) : Nat := n * (n + 1) / 2

theorem tri_succ (n : Nat) : tri (n + 1) = tri n + n + 1 := by
  unfold tri
  have h : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by
    induction n with
    | zero => rfl
    | succ k _ =>
        simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
        omega
  rw [h, Nat.add_mul_div_left _ _ (by omega)]
  omega

theorem tri_mono {a b : Nat} (h : a ≤ b) : tri a ≤ tri b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [tri_succ]; omega

/-- Cantor pairing function `Nat × Nat → Nat`. -/
def natPair (a b : Nat) : Nat := tri (a + b) + b

theorem natPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : natPair a₁ b₁ = natPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold natPair at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_cases hlt : a₁ + b₁ < a₂ + b₂
    · have h1 : tri (a₁ + b₁ + 1) ≤ tri (a₂ + b₂) := tri_mono hlt
      rw [tri_succ] at h1
      omega
    · by_cases hgt : a₂ + b₂ < a₁ + b₁
      · have h1 : tri (a₂ + b₂ + 1) ≤ tri (a₁ + b₁) := tri_mono hgt
        rw [tri_succ] at h1
        omega
      · omega
  rw [hsum] at h
  omega

/-- Bijective encoding of integers into `Nat`. -/
def encInt : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem encInt_inj {x y : Int} (h : encInt x = encInt y) : x = y := by
  cases x <;> cases y <;> simp only [encInt] at h ⊢ <;>
    (first | exact congrArg Int.ofNat (by omega) | exact congrArg Int.negSucc (by omega) | omega)

/-- Injective encoding of `List Nat` into `Nat`. -/
def encListNat : List Nat → Nat
  | [] => 0
  | x :: xs => natPair x (encListNat xs) + 1

theorem encListNat_inj {xs ys : List Nat} (h : encListNat xs = encListNat ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [encListNat] at h
  | cons x xs ih =>
      cases ys with
      | nil => simp [encListNat] at h
      | cons y ys =>
          simp only [encListNat, Nat.add_right_cancel_iff] at h
          have hp := natPair_inj h
          rw [hp.1, ih hp.2]

/-- Injective encoding of `String` into `Nat`. -/
def encString (s : String) : Nat :=
  encListNat (s.toList.map Char.toNat)

theorem encString_inj {s₁ s₂ : String} (h : encString s₁ = encString s₂) : s₁ = s₂ := by
  unfold encString at h
  have hl := encListNat_inj h
  have hc : s₁.toList = s₂.toList := by
    have go : ∀ (a b : List Char), a.map Char.toNat = b.map Char.toNat → a = b := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp_all
      | cons x xs ih =>
          intro b hb
          cases b with
          | nil => simp at hb
          | cons y ys =>
              simp only [List.map_cons, List.cons.injEq] at hb
              exact congrArg₂ List.cons (Char.ext (UInt32.ext hb.1)) (ih ys hb.2)
    exact go _ _ hl
  exact String.ext_iff.mpr hc

mutual
/-- Total injective encoding of arbitrary `TCalcSpec.Term` values into `Nat`. -/
def encTermNat : TTerm → Nat
  | .app s args => natPair 0 (natPair (encString s) (encTermListNat args))
  | .code n => natPair 1 (encInt n)
  | .str s => natPair 2 (encString s)
  | .name k => natPair 3 k
  | .var k => natPair 4 k
  | .loc k => natPair 5 k
  | .fresh k => natPair 6 k
  | .bvar k => natPair 7 k
  | .lam b => natPair 8 (encTermNat b)

/-- Companion injective encoding for lists of `TCalcSpec.Term`. -/
def encTermListNat : List TTerm → Nat
  | [] => 0
  | t :: ts => natPair (encTermNat t) (encTermListNat ts) + 1
end

mutual
theorem encTermNat_inj {t₁ t₂ : TTerm} (h : encTermNat t₁ = encTermNat t₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp only [encTermNat] at h
  all_goals first
    | exact absurd (natPair_inj h).1 (by decide)
    | (have hp := natPair_inj (natPair_inj h).2
       exact congrArg₂ TCalcSpec.Term.app (encString_inj hp.1) (encTermListNat_inj hp.2))
    | exact congrArg TCalcSpec.Term.code (encInt_inj (natPair_inj h).2)
    | exact congrArg TCalcSpec.Term.str (encString_inj (natPair_inj h).2)
    | exact congrArg TCalcSpec.Term.name (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.var (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.loc (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.fresh (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.bvar (natPair_inj h).2
    | exact congrArg TCalcSpec.Term.lam (encTermNat_inj (natPair_inj h).2)

theorem encTermListNat_inj {xs ys : List TTerm}
    (h : encTermListNat xs = encTermListNat ys) : xs = ys := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [encTermListNat] at h
  | cons x xs =>
      cases ys with
      | nil => simp [encTermListNat] at h
      | cons y ys =>
          simp only [encTermListNat, Nat.add_right_cancel_iff] at h
          have hp := natPair_inj h
          exact congrArg₂ List.cons (encTermNat_inj hp.1) (encTermListNat_inj hp.2)
end

/-- Computable decidable equality on `TTerm` witnessed by `encTermNat_inj`. -/
def decEqTTerm (a b : TTerm) : Decidable (a = b) :=
  decidable_of_iff (encTermNat a = encTermNat b) ⟨encTermNat_inj, congrArg encTermNat⟩

/-- Boolean equality on `TTerm` agreeing with propositional equality. -/
def termEqB (a b : TTerm) : Bool := decide (encTermNat a = encTermNat b)

@[simp] theorem termEqB_eq_true (a b : TTerm) : termEqB a b = true ↔ a = b := by
  unfold termEqB
  simp only [decide_eq_true_eq]
  exact ⟨encTermNat_inj, congrArg encTermNat⟩

@[simp] theorem termEqB_eq_false (a b : TTerm) : termEqB a b = false ↔ a ≠ b := by
  unfold termEqB
  simp only [decide_eq_false_iff_not]
  exact ⟨fun h he => h (congrArg encTermNat he), fun h he => h (encTermNat_inj he)⟩

@[simp] theorem termEqB_refl (a : TTerm) : termEqB a a = true :=
  (termEqB_eq_true a a).mpr rfl

/-! ## Term constructors matching `MicromathKernel.tcalc` -/

abbrev mkSym (s : String) : TTerm := .app s []
abbrev mkOk : TTerm := mkSym "ok"
abbrev mkTt : TTerm := mkSym "tt"
abbrev mkFf : TTerm := mkSym "ff"
abbrev mkNone : TTerm := mkSym "none"
abbrev mkSome (t : TTerm) : TTerm := .app "some" [t]
abbrev mkPair (a b : TTerm) : TTerm := .app "pair" [a, b]
abbrev mkVInc : TTerm := mkSym "v-inc"
abbrev mkVPrv : TTerm := mkSym "v-prv"
abbrev mkVDis : TTerm := mkSym "v-dis"
abbrev mkBz : TTerm := mkSym "bz"
abbrev mkB0 (t : TTerm) : TTerm := .app "b0" [t]
abbrev mkB1 (t : TTerm) : TTerm := .app "b1" [t]
abbrev mkOne : TTerm := mkB1 mkBz
abbrev mkApp (f x y : TTerm) : TTerm := .app "app" [f, x, y]
abbrev mkEq (o rhs : TTerm) : TTerm := .app "eq" [o, rhs]
abbrev mkRoles (tr fa ch : TTerm) : TTerm := .app "roles" [tr, fa, ch]

/-! ## Canonical unbounded LSB-first binary naturals -/

/-- Strict canonical encoding of a natural number as an LSB-first binary `TTerm`
    with no trailing zero bits (`0 ↦ bz`, `1 ↦ (b1 bz)`, `2 ↦ (b0 (b1 bz))`, ...). -/
def ofBinNat (n : Nat) : TTerm :=
  if n = 0 then mkBz
  else if n % 2 = 0 then mkB0 (ofBinNat (n / 2))
  else mkB1 (ofBinNat (n / 2))
termination_by n
decreasing_by all_goals omega

@[simp] theorem ofBinNat_zero : ofBinNat 0 = mkBz := by
  rw [ofBinNat]; simp

@[simp] theorem ofBinNat_one : ofBinNat 1 = mkOne := by
  rw [ofBinNat]; simp [mkOne, ofBinNat_zero]

theorem ofBinNat_two_mul {k : Nat} (hk : 0 < k) :
    ofBinNat (2 * k) = mkB0 (ofBinNat k) := by
  rw [ofBinNat]
  have hne : 2 * k ≠ 0 := by omega
  have hmod : (2 * k) % 2 = 0 := by omega
  have hdiv : (2 * k) / 2 = k := by omega
  simp [hne, hmod, hdiv]

theorem ofBinNat_two_mul_add_one (k : Nat) :
    ofBinNat (2 * k + 1) = mkB1 (ofBinNat k) := by
  rw [ofBinNat]
  have hdiv : (2 * k + 1) / 2 = k := by omega
  simp [hdiv]

/-- Inductive strict canonicality for positive binary naturals (`bin-pos`). -/
inductive CanonBinPos : TTerm → Nat → Prop where
  | one : CanonBinPos mkOne 1
  | even {t n} : CanonBinPos t n → CanonBinPos (mkB0 t) (2 * n)
  | odd {t n} : CanonBinPos t n → CanonBinPos (mkB1 t) (2 * n + 1)

/-- Inductive strict canonicality for non-negative binary naturals (`bin-wf`). -/
inductive CanonBin : TTerm → Nat → Prop where
  | zero : CanonBin mkBz 0
  | pos {t n} : CanonBinPos t n → CanonBin t n

/-- Total strict decoder for positive canonical binary naturals. -/
def toCanonBinPos? : TTerm → Option Nat
  | .app "b1" [.app "bz" []] => some 1
  | .app "b0" [t] => (toCanonBinPos? t).map (2 * ·)
  | .app "b1" [t] => (toCanonBinPos? t).map (2 * · + 1)
  | _ => none

/-- Total strict decoder for non-negative canonical binary naturals (rejects `(b0 bz)`). -/
def toCanonBin? : TTerm → Option Nat
  | .app "bz" [] => some 0
  | t => toCanonBinPos? t

theorem CanonBinPos.pos {t : TTerm} {n : Nat} (h : CanonBinPos t n) : 0 < n := by
  induction h with
  | one => decide
  | even _ ih => omega
  | odd _ ih => omega

theorem CanonBinPos.ne_bz {t : TTerm} {n : Nat} (h : CanonBinPos t n) : t ≠ mkBz := by
  cases h <;> intro heq <;> exact absurd (TCalcSpec.Term.app.inj heq).1 (by decide)

theorem CanonBinPos.ofBinNat_eq {t : TTerm} {n : Nat} (h : CanonBinPos t n) :
    ofBinNat n = t := by
  induction h with
  | one => exact ofBinNat_one
  | even hp ih => rw [ofBinNat_two_mul hp.pos, ih]
  | odd _ ih => rw [ofBinNat_two_mul_add_one, ih]

theorem CanonBinPos.toCanonBinPos?_eq {t : TTerm} {n : Nat} (h : CanonBinPos t n) :
    toCanonBinPos? t = some n := by
  induction h with
  | one => rfl
  | even _ ih => simp [toCanonBinPos?, ih]
  | odd hp ih =>
      have hne : _ ≠ mkBz := hp.ne_bz
      cases hp with
      | one => rfl
      | even _ => simp [toCanonBinPos?, ih]
      | odd _ => simp [toCanonBinPos?, ih]

theorem canonBinPos_of_toCanonBinPos? {t : TTerm} {n : Nat}
    (h : toCanonBinPos? t = some n) : CanonBinPos t n := by
  unfold toCanonBinPos? at h
  split at h
  · cases Option.some.inj h; exact .one
  · next u =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact .even (canonBinPos_of_toCanonBinPos? hk)
  · next u _ =>
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨k, hk, rfl⟩ := h
      exact .odd (canonBinPos_of_toCanonBinPos? hk)
  · cases h
termination_by sizeOf t

theorem CanonBin.ofBinNat_eq {t : TTerm} {n : Nat} (h : CanonBin t n) : ofBinNat n = t := by
  cases h with
  | zero => exact ofBinNat_zero
  | pos hp => exact hp.ofBinNat_eq

theorem CanonBin.toCanonBin?_eq {t : TTerm} {n : Nat} (h : CanonBin t n) :
    toCanonBin? t = some n := by
  cases h with
  | zero => rfl
  | pos hp =>
      cases hp with
      | one => rfl
      | even hp' => simp [toCanonBin?, toCanonBinPos?, hp'.toCanonBinPos?_eq]
      | odd hp' =>
          have h1 := (CanonBinPos.odd hp').toCanonBinPos?_eq
          simpa [toCanonBin?] using h1

theorem canonBin_of_toCanonBin? {t : TTerm} {n : Nat}
    (h : toCanonBin? t = some n) : CanonBin t n := by
  unfold toCanonBin? at h
  split at h
  · cases Option.some.inj h; exact .zero
  · exact .pos (canonBinPos_of_toCanonBinPos? h)

theorem toCanonBin?_iff (t : TTerm) (n : Nat) : toCanonBin? t = some n ↔ CanonBin t n :=
  ⟨canonBin_of_toCanonBin?, CanonBin.toCanonBin?_eq⟩

theorem canonBinPos_ofBinNat {n : Nat} (hn : 0 < n) : CanonBinPos (ofBinNat n) n := by
  by_cases h1 : n = 1
  · subst h1; rw [ofBinNat_one]; exact .one
  · by_cases hev : n % 2 = 0
    · have hk : 0 < n / 2 := by omega
      have heq : 2 * (n / 2) = n := by omega
      have ih := canonBinPos_ofBinNat hk
      rw [← heq, ofBinNat_two_mul hk]
      exact .even ih
    · have hk : 0 < n / 2 := by omega
      have heq : 2 * (n / 2) + 1 = n := by omega
      have ih := canonBinPos_ofBinNat hk
      rw [← heq, ofBinNat_two_mul_add_one]
      exact .odd ih
termination_by n
decreasing_by all_goals omega

theorem canonBin_ofBinNat (n : Nat) : CanonBin (ofBinNat n) n := by
  cases n with
  | zero => rw [ofBinNat_zero]; exact .zero
  | succ k => exact .pos (canonBinPos_ofBinNat (Nat.succ_pos k))

@[simp] theorem toCanonBin?_ofBinNat (n : Nat) : toCanonBin? (ofBinNat n) = some n :=
  (canonBin_ofBinNat n).toCanonBin?_eq

theorem ofBinNat_inj {m n : Nat} (h : ofBinNat m = ofBinNat n) : m = n := by
  have hm := toCanonBin?_ofBinNat m
  rw [h, toCanonBin?_ofBinNat] at hm
  exact (Option.some.inj hm).symm

theorem CanonBin.one : CanonBin mkOne 1 := .pos .one

theorem CanonBin.unique_val {t : TTerm} {m n : Nat}
    (hm : CanonBin t m) (hn : CanonBin t n) : m = n := by
  have h1 := hm.toCanonBin?_eq
  rw [hn.toCanonBin?_eq] at h1
  exact (Option.some.inj h1).symm

theorem CanonBin.unique_term {t₁ t₂ : TTerm} {n : Nat}
    (h1 : CanonBin t₁ n) (h2 : CanonBin t₂ n) : t₁ = t₂ := by
  rw [← h1.ofBinNat_eq, ← h2.ofBinNat_eq]

theorem CanonBin.eq_iff {t₁ t₂ : TTerm} {n₁ n₂ : Nat}
    (h1 : CanonBin t₁ n₁) (h2 : CanonBin t₂ n₂) : t₁ = t₂ ↔ n₁ = n₂ :=
  ⟨fun ht => by subst ht; exact h1.unique_val h2,
   fun hn => by subst hn; exact h1.unique_term h2⟩

theorem CanonBin.eq_zero_iff {t : TTerm} {n : Nat} (h : CanonBin t n) :
    t = mkBz ↔ n = 0 :=
  h.eq_iff .zero

theorem CanonBin.b0_inv {u : TTerm} {n : Nat} (h : CanonBin (mkB0 u) n) :
    ∃ k, n = 2 * k ∧ 0 < k ∧ CanonBinPos u k ∧ CanonBin u k := by
  generalize ht : mkB0 u = t at h
  cases h with
  | zero => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
  | pos hp =>
      cases hp with
      | one => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
      | even hu =>
          have harg := (List.cons.inj (TCalcSpec.Term.app.inj ht).2).1
          subst harg
          exact ⟨_, rfl, hu.pos, hu, .pos hu⟩
      | odd _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)

theorem CanonBin.b1_inv {u : TTerm} {n : Nat} (h : CanonBin (mkB1 u) n) :
    ∃ k, n = 2 * k + 1 ∧ CanonBin u k := by
  generalize ht : mkB1 u = t at h
  cases h with
  | zero => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
  | pos hp =>
      cases hp with
      | one =>
          have harg := (List.cons.inj (TCalcSpec.Term.app.inj ht).2).1
          subst harg
          exact ⟨0, rfl, .zero⟩
      | even _ => exact absurd (TCalcSpec.Term.app.inj ht).1 (by decide)
      | odd hu =>
          have harg := (List.cons.inj (TCalcSpec.Term.app.inj ht).2).1
          subst harg
          exact ⟨_, rfl, .pos hu⟩

theorem CanonBin.not_b0_bz : ¬ ∃ n, CanonBin (mkB0 mkBz) n := by
  rintro ⟨n, hn⟩
  obtain ⟨_, _, _, hu, _⟩ := hn.b0_inv
  exact hu.ne_bz rfl

/-! ## Single total translation for claims, roles, verdicts, and inferences -/

/-- Canonical encoding of a `Micromath.Claim` as `(eq out (app f x y))`. -/
def ofClaim (c : Claim) : TTerm :=
  mkEq (ofBinNat c.out) (mkApp (ofBinNat c.f) (ofBinNat c.x) (ofBinNat c.y))

/-- Total strict decoder for `Micromath.Claim` (rejects any non-canonical binary numeral). -/
def toClaim? : TTerm → Option Claim
  | .app "eq" [o, .app "app" [f, x, y]] => do
      let no ← toCanonBin? o
      let nf ← toCanonBin? f
      let nx ← toCanonBin? x
      let ny ← toCanonBin? y
      pure ⟨no, nf, nx, ny⟩
  | _ => none

/-- Predicate asserting `t` is the unique canonical `TTerm` encoding of claim `c`. -/
def CanonClaim (t : TTerm) (c : Claim) : Prop :=
  t = ofClaim c

@[simp] theorem toClaim?_ofClaim (c : Claim) : toClaim? (ofClaim c) = some c := by
  simp [toClaim?, ofClaim]

theorem ofClaim_inj {c₁ c₂ : Claim} (h : ofClaim c₁ = ofClaim c₂) : c₁ = c₂ := by
  have h1 := toClaim?_ofClaim c₁
  rw [h, toClaim?_ofClaim] at h1
  exact (Option.some.inj h1).symm

theorem toClaim?_iff (t : TTerm) (c : Claim) : toClaim? t = some c ↔ CanonClaim t c := by
  constructor
  · intro h
    cases t with
    | app s args =>
        cases args with
        | nil => simp [toClaim?] at h
        | cons o rest =>
            cases rest with
            | nil => simp [toClaim?] at h
            | cons rhs tail =>
                cases tail with
                | cons _ _ => simp [toClaim?] at h
                | nil =>
                    by_cases hs : s = "eq"
                    · subst hs
                      cases rhs with
                      | app s2 args2 =>
                          by_cases hs2 : s2 = "app"
                          · subst hs2
                            match args2 with
                            | [f, x, y] =>
                                simp only [toClaim?, Option.bind_eq_bind, Option.bind_eq_some_iff,
                                  Option.pure_def, Option.some.injEq] at h
                                obtain ⟨no, ho, nf, hf, nx, hx, ny, hy, rfl⟩ := h
                                unfold CanonClaim ofClaim
                                rw [(canonBin_of_toCanonBin? ho).ofBinNat_eq,
                                    (canonBin_of_toCanonBin? hf).ofBinNat_eq,
                                    (canonBin_of_toCanonBin? hx).ofBinNat_eq,
                                    (canonBin_of_toCanonBin? hy).ofBinNat_eq]
                            | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
                                simp [toClaim?] at h
                          · unfold toClaim? at h; split at h <;> simp_all
                      | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ =>
                          simp [toClaim?] at h
                    · unfold toClaim? at h; split at h <;> simp_all
    | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ | lam _ =>
        simp [toClaim?] at h
  · rintro rfl; exact toClaim?_ofClaim c

theorem canonClaim_mk {o f x y : TTerm} {no nf nx ny : Nat}
    (ho : CanonBin o no) (hf : CanonBin f nf) (hx : CanonBin x nx) (hy : CanonBin y ny) :
    CanonClaim (mkEq o (mkApp f x y)) ⟨no, nf, nx, ny⟩ := by
  unfold CanonClaim ofClaim
  rw [ho.ofBinNat_eq, hf.ofBinNat_eq, hx.ofBinNat_eq, hy.ofBinNat_eq]

theorem canonClaim_fields {o f x y : TTerm} {c : Claim}
    (h : CanonClaim (mkEq o (mkApp f x y)) c) :
    CanonBin o c.out ∧ CanonBin f c.f ∧ CanonBin x c.x ∧ CanonBin y c.y := by
  unfold CanonClaim ofClaim at h
  injection h with _ hargs
  injection hargs with ho hrest
  injection hrest with hrhs _
  injection hrhs with _ hargs2
  injection hargs2 with hf hr1
  injection hr1 with hx hr2
  injection hr2 with hy _
  subst ho; subst hf; subst hx; subst hy
  exact ⟨canonBin_ofBinNat _, canonBin_ofBinNat _, canonBin_ofBinNat _, canonBin_ofBinNat _⟩

theorem ofClaim_default :
    ofClaim (projectionFirst 0 0) = mkEq mkBz (mkApp mkBz mkBz mkBz) := by
  simp [ofClaim, projectionFirst]

theorem ofClaim_inconsistent :
    ofClaim ⟨0, 1, 0, 1⟩ = mkEq mkBz (mkApp mkOne mkBz mkOne) := by
  simp [ofClaim]

/-- Snapshot v4 semantic roles (`0` denotes an absent role). -/
structure SnapRoles where
  truth : Symbol
  falsity : Symbol
  challenge : Symbol
  deriving DecidableEq, Repr

/-- Canonical encoding of `SnapRoles` as `(roles tr fa ch)`. -/
def ofRoles (r : SnapRoles) : TTerm :=
  mkRoles (ofBinNat r.truth) (ofBinNat r.falsity) (ofBinNat r.challenge)

/-- Total strict decoder for `SnapRoles`. -/
def toRoles? : TTerm → Option SnapRoles
  | .app "roles" [tr, fa, ch] => do
      let ntr ← toCanonBin? tr
      let nfa ← toCanonBin? fa
      let nch ← toCanonBin? ch
      pure ⟨ntr, nfa, nch⟩
  | _ => none

@[simp] theorem toRoles?_ofRoles (r : SnapRoles) : toRoles? (ofRoles r) = some r := by
  simp [toRoles?, ofRoles]

theorem ofRoles_inj {r₁ r₂ : SnapRoles} (h : ofRoles r₁ = ofRoles r₂) : r₁ = r₂ := by
  have h1 := toRoles?_ofRoles r₁
  rw [h, toRoles?_ofRoles] at h1
  exact (Option.some.inj h1).symm

/-- Role admissibility relative to snapshot frontier (`0` = absent, else `1 < r ≤ frontier`). -/
def RoleOk (frontier r : Symbol) : Prop :=
  r = 0 ∨ (1 < r ∧ r ≤ frontier)

/-- Pairwise distinctness for optional (`0` = absent) roles. -/
def OptDistinct (a b : Symbol) : Prop :=
  a ≠ 0 → b ≠ 0 → a ≠ b

/-- Snapshot v4 role validity matching `snapshot_roles_valid`. -/
structure SnapRoles.Valid (frontier : Symbol) (r : SnapRoles) : Prop where
  truthOk : RoleOk frontier r.truth
  falsityOk : RoleOk frontier r.falsity
  challengeOk : RoleOk frontier r.challenge
  trNeFa : OptDistinct r.truth r.falsity
  trNeCh : OptDistinct r.truth r.challenge
  faNeCh : OptDistinct r.falsity r.challenge

/-- Final proof-stream verdict matching `check-solution.c`. -/
inductive Verdict where
  | inconsistent
  | proven
  | disproven
  deriving DecidableEq, Repr

/-- Encoding of `Verdict` as `v-inc`, `v-prv`, `v-dis`. -/
def ofVerdict : Verdict → TTerm
  | .inconsistent => mkVInc
  | .proven => mkVPrv
  | .disproven => mkVDis

/-- Total decoder for `Verdict`. -/
def toVerdict? : TTerm → Option Verdict
  | .app "v-inc" [] => some .inconsistent
  | .app "v-prv" [] => some .proven
  | .app "v-dis" [] => some .disproven
  | _ => none

@[simp] theorem toVerdict?_ofVerdict (v : Verdict) : toVerdict? (ofVerdict v) = some v := by
  cases v <;> rfl

/-- Total decoder from `Op` terms to `InstructionSemantics.Inference`. -/
def toInference? : TTerm → Option Inference
  | .app "op-proj1" [x, y] => do
      let nx ← toCanonBin? x
      let ny ← toCanonBin? y
      pure (.proj1 nx ny)
  | .app "op-proj2" [x, y] => do
      let nx ← toCanonBin? x
      let ny ← toCanonBin? y
      pure (.proj2 nx ny)
  | .app "op-refl" [a] => do
      let na ← toCanonBin? a
      pure (.refl na)
  | .app "op-sub1" [.app "pair" [sm, su], .app "pair" [sv, sx]] =>
      some (.subst1 (encTermNat sm) (encTermNat su) (encTermNat sv) (encTermNat sx))
  | .app "op-sub2" [.app "pair" [sm, su], .app "pair" [sv, sx]] =>
      some (.subst2 (encTermNat sm) (encTermNat su) (encTermNat sv) (encTermNat sx))
  | _ => none

/-! ## Finite mutable slot association table & `InstructionSemantics.State` bridge -/

abbrev SlotAssoc := List (TTerm × Claim)

/-- No duplicate slot keys in a `SlotAssoc`. -/
def NodupKeys (xs : SlotAssoc) : Prop := (xs.map Prod.fst).Nodup

/-- Look up the live claim in slot `s`, or `none` if unset. -/
def lookupSlot : SlotAssoc → TTerm → Option Claim
  | [], _ => none
  | (k, c) :: rest, s => if termEqB k s then some c else lookupSlot rest s

/-- Read slot `s`, returning `projectionFirst 0 0` when unset. -/
def readSlot (xs : SlotAssoc) (s : TTerm) : Claim :=
  (lookupSlot xs s).getD (projectionFirst 0 0)

/-- Insert or overwrite slot `dest` with claim `c`, removing any prior entry for `dest`. -/
def setSlot (xs : SlotAssoc) (dest : TTerm) (c : Claim) : SlotAssoc :=
  (dest, c) :: xs.filter (fun p => !termEqB p.1 dest)

/-- Translate a `SlotAssoc` into a total `Nat → Claim` table indexed by `encTermNat`. -/
def toSlotFn (xs : SlotAssoc) (k : Nat) : Claim :=
  match xs.find? (fun p => decide (encTermNat p.1 = k)) with
  | some (_, c) => c
  | none => projectionFirst 0 0

theorem lookupSlot_eq_some_of_mem {xs : SlotAssoc} (hnd : NodupKeys xs)
    {s : TTerm} {c : Claim} (hm : (s, c) ∈ xs) : lookupSlot xs s = some c := by
  induction xs with
  | nil => cases hm
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [NodupKeys, List.map_cons, List.nodup_cons, List.mem_map, Prod.exists,
        exists_and_right, exists_eq_right, not_exists] at hnd
      simp only [List.mem_cons] at hm
      rcases hm with heq | hm
      · injection heq with hk hv; subst hk; subst hv
        simp [lookupSlot]
      · have hne : k ≠ s := fun he => by subst he; exact hnd.1 c hm
        simp [lookupSlot, (termEqB_eq_false k s).mpr hne, ih hnd.2 hm]

theorem mem_of_lookupSlot_eq_some {xs : SlotAssoc} {s : TTerm} {c : Claim}
    (h : lookupSlot xs s = some c) : (s, c) ∈ xs := by
  induction xs with
  | nil => simp [lookupSlot] at h
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [lookupSlot] at h
      split at h
      · next heq =>
          have hks := (termEqB_eq_true k s).mp heq
          injection h with hvc
          subst hks; subst hvc
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem lookupSlot_iff_mem {xs : SlotAssoc} (hnd : NodupKeys xs) (s : TTerm) (c : Claim) :
    lookupSlot xs s = some c ↔ (s, c) ∈ xs :=
  ⟨mem_of_lookupSlot_eq_some, lookupSlot_eq_some_of_mem hnd⟩

theorem lookupSlot_eq_none_iff {xs : SlotAssoc} (s : TTerm) :
    lookupSlot xs s = none ↔ ∀ c, (s, c) ∉ xs := by
  induction xs with
  | nil => simp [lookupSlot]
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [lookupSlot]
      by_cases hks : k = s
      · subst hks
        simp only [termEqB_refl, ↓reduceIte, reduceCtorEq, false_iff, not_forall, not_not]
        exact ⟨v, List.mem_cons_self⟩
      · simp only [(termEqB_eq_false k s).mpr hks, Bool.false_eq_true, ↓reduceIte, ih,
          List.mem_cons, not_or]
        constructor
        · intro h c
          refine ⟨fun heq => by injection heq with hk _; exact hks hk.symm, h c⟩
        · intro h c; exact (h c).2

theorem nodupKeys_setSlot {xs : SlotAssoc} (hnd : NodupKeys xs) (dest : TTerm) (c : Claim) :
    NodupKeys (setSlot xs dest c) := by
  simp only [NodupKeys, setSlot, List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter,
    Bool.not_eq_true', termEqB_eq_false]
  constructor
  · rintro ⟨⟨k, v⟩, ⟨_, hne⟩, rfl⟩; exact hne rfl
  · induction xs with
    | nil => simp
    | cons p rest ih =>
        obtain ⟨k, v⟩ := p
        simp only [NodupKeys, List.map_cons, List.nodup_cons] at hnd
        simp only [List.filter_cons]
        split
        · simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_filter]
          refine ⟨?_, ih hnd.2⟩
          rintro ⟨q, ⟨hq, _⟩, rfl⟩
          exact hnd.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
        · exact ih hnd.2

theorem mem_setSlot_iff {xs : SlotAssoc} {dest s : TTerm} {c v : Claim} :
    (s, v) ∈ setSlot xs dest c ↔ (s = dest ∧ v = c) ∨ (s ≠ dest ∧ (s, v) ∈ xs) := by
  simp only [setSlot, List.mem_cons, Prod.mk.injEq, List.mem_filter, Bool.not_eq_true',
    termEqB_eq_false, and_comm]

theorem lookupSlot_setSlot_self (xs : SlotAssoc) (dest : TTerm) (c : Claim) :
    lookupSlot (setSlot xs dest c) dest = some c := by
  simp [setSlot, lookupSlot]

theorem lookupSlot_setSlot_ne (xs : SlotAssoc) {dest s : TTerm} (hne : s ≠ dest) (c : Claim) :
    lookupSlot (setSlot xs dest c) s = lookupSlot xs s := by
  simp only [setSlot, lookupSlot, (termEqB_eq_false dest s).mpr hne.symm,
    Bool.false_eq_true, ↓reduceIte]
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      by_cases hkd : k = dest
      · subst hkd
        simp [lookupSlot, (termEqB_eq_false k s).mpr hne.symm, ih]
      · simp only [List.filter_cons, (termEqB_eq_false k dest).mpr hkd, Bool.not_false,
          ↓reduceIte, lookupSlot]
        split
        · rfl
        · exact ih

theorem toSlotFn_enc (xs : SlotAssoc) (s : TTerm) :
    toSlotFn xs (encTermNat s) = readSlot xs s := by
  unfold toSlotFn readSlot
  induction xs with
  | nil => rfl
  | cons p rest ih =>
      obtain ⟨k, v⟩ := p
      simp only [List.find?_cons, lookupSlot, termEqB]
      by_cases he : encTermNat k = encTermNat s <;> simp [he, ih]

theorem toSlotFn_setSlot (xs : SlotAssoc) (dest : TTerm) (c : Claim) :
    toSlotFn (setSlot xs dest c) = Function.update (toSlotFn xs) (encTermNat dest) c := by
  funext k
  by_cases hk : k = encTermNat dest
  · subst hk
    rw [toSlotFn_enc, Function.update_self]
    simp [readSlot, lookupSlot_setSlot_self]
  · rw [Function.update_of_ne hk]
    have hneq : decide (encTermNat dest = k) = false :=
      decide_eq_false (fun h => hk h.symm)
    have hfind :
        (xs.filter (fun p => !termEqB p.1 dest)).find? (fun p => decide (encTermNat p.1 = k)) =
          xs.find? (fun p => decide (encTermNat p.1 = k)) := by
      induction xs with
      | nil => rfl
      | cons p rest ih =>
          obtain ⟨s, v⟩ := p
          by_cases hsd : s = dest
          · subst hsd
            simp [hneq, ih]
          · simp only [List.filter_cons, (termEqB_eq_false s dest).mpr hsd, Bool.not_false,
              ↓reduceIte, List.find?_cons]
            cases decide (encTermNat s = k) <;> simp [ih]
    simp [toSlotFn, setSlot, hneq, hfind]

theorem toSlotFn_cons_fresh (xs : SlotAssoc) (dest : TTerm) (c : Claim)
    (hfresh : ∀ v, (dest, v) ∉ xs) :
    setSlot xs dest c = (dest, c) :: xs := by
  unfold setSlot
  congr 1
  rw [List.filter_eq_self]
  intro ⟨k, v⟩ hm
  simp only [Bool.not_eq_true', termEqB_eq_false]
  intro heq; subst heq; exact hfresh v hm

theorem mem_range_toSlotFn {xs : SlotAssoc} {c : Claim}
    (hc : c ∈ Set.range (toSlotFn xs)) :
    c = projectionFirst 0 0 ∨ ∃ s, (s, c) ∈ xs := by
  obtain ⟨k, rfl⟩ := hc
  unfold toSlotFn
  cases hf : xs.find? (fun p => decide (encTermNat p.1 = k)) with
  | none => exact .inl rfl
  | some p =>
      exact .inr ⟨p.1, List.mem_of_find?_eq_some hf⟩

/-! ## Transactional store update (`take`-and-republish) -/

/-- Exact atomic transactional store update: delete `taken`, then insert `added`
    (so same-fact overwrite `t ∈ taken ∩ added` keeps `t` live). -/
def txUpdate (store : TTerm → Prop) (taken added : List TTerm) : TTerm → Prop :=
  fun t => t ∈ added ∨ (store t ∧ t ∉ taken)

/-! ## Static derivation, certificate, and model-theoretic verdict bridges -/

theorem derives_mono {S T : Set Claim} (hsub : ∀ c, c ∈ S → c ∈ T)
    {c : Claim} (hd : Derives S c) : Derives T c := by
  induction hd with
  | assumption hm => exact .assumption (hsub _ hm)
  | projectionFirst a b => exact .projectionFirst a b
  | projectionSecond a b => exact .projectionSecond a b
  | reflexivity a => exact .reflexivity a
  | substitute1 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute1 ih1 ih2 ih3 ih4 hok
  | substitute2 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute2 ih1 ih2 ih3 ih4 hok

theorem derives_elim_default {S : Set Claim} {c : Claim}
    (hd : Derives (insert (projectionFirst 0 0) S) c) : Derives S c := by
  induction hd with
  | assumption hm =>
      rcases hm with rfl | hm
      · exact .projectionFirst 0 0
      · exact .assumption hm
  | projectionFirst a b => exact .projectionFirst a b
  | projectionSecond a b => exact .projectionSecond a b
  | reflexivity a => exact .reflexivity a
  | substitute1 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute1 ih1 ih2 ih3 ih4 hok
  | substitute2 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute2 ih1 ih2 ih3 ih4 hok

theorem derives_cut {S T : Set Claim} (hall : ∀ c ∈ S, Derives T c)
    {c : Claim} (hd : Derives S c) : Derives T c := by
  induction hd with
  | assumption hm => exact hall _ hm
  | projectionFirst a b => exact .projectionFirst a b
  | projectionSecond a b => exact .projectionSecond a b
  | reflexivity a => exact .reflexivity a
  | substitute1 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute1 ih1 ih2 ih3 ih4 hok
  | substitute2 _ _ _ _ hok ih1 ih2 ih3 ih4 => exact .substitute2 ih1 ih2 ih3 ih4 hok

theorem range_toSlotFn_derives_axioms (xs : SlotAssoc) {c : Claim}
    (hc : c ∈ Set.range (toSlotFn xs)) :
    Derives (Checking.basis (xs.map Prod.snd)) c := by
  rcases mem_range_toSlotFn hc with rfl | ⟨s, hmem⟩
  · exact .projectionFirst 0 0
  · exact .assumption (List.mem_map.mpr ⟨(s, c), hmem, rfl⟩)

theorem substitute1?_of_pattern (x t u w u1 a b w1 x1 : Symbol) :
    substitute1? ⟨x, t, u, w⟩ ⟨u1, u, a, b⟩ ⟨w1, w, a, b⟩ ⟨x1, x, a, b⟩ =
      some ⟨x1, t, u1, w1⟩ := by
  unfold substitute1?
  exact ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem substitute2?_of_pattern (x t u w u1 a b w1 x1 : Symbol) :
    substitute2? ⟨x, t, u, w⟩ ⟨u1, u, a, b⟩ ⟨w1, w, a, b⟩ ⟨x1, t, u1, w1⟩ =
      some ⟨x1, x, a, b⟩ := by
  unfold substitute2?
  exact ite_eq_left ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forces_of_bounded {D : Type _} {frontier : Nat} {base : Assignment D} {c : Claim}
    (hb : Bounded frontier c) (hh : Holds base c) : Forces frontier base c := by
  intro cand hag a b
  rcases hb with ⟨ho, hf, hx, hy⟩
  rw [hag c.out ho, hag c.f hf, hag c.x hx, hag c.y hy]
  exact hh a b

theorem holds_of_agrees_bounded {D : Type _} {frontier : Nat} {base final : Assignment D}
    {c : Claim} (hag : AgreesThrough frontier base final) (hb : Bounded frontier c)
    (hh : Holds final c) : Holds base c := by
  intro a b
  rcases hb with ⟨ho, hf, hx, hy⟩
  have h := hh a b
  rw [hag c.out ho, hag c.f hf, hag c.x hx, hag c.y hy] at h
  exact h

/-- Any bounded snapshot whose axioms hold pointwise under `base` is uniformly valid. -/
theorem uniformlyValid_of_bounded {D : Type _} {frontier : Nat} {base : Assignment D}
    {axioms : Set Claim}
    (hb : ∀ c ∈ axioms, Bounded frontier c)
    (hh : ∀ c ∈ axioms, Holds base c) :
    UniformlyValid frontier base axioms :=
  fun c hc => forces_of_bounded (hb c hc) (hh c hc)

/-- Converting a `UniformlyValid` snapshot axiom list into `InstructionSemantics.Valid`. -/
theorem snapState_valid {D : Type _} {initFrontier : Nat} {snapSlots : SlotAssoc}
    {base : Assignment D}
    (halloc : 1 ≤ initFrontier)
    (hproj : Projects base)
    (hax : UniformlyValid initFrontier base (Checking.basis (snapSlots.map Prod.snd))) :
    InstructionSemantics.Valid ⟨initFrontier, toSlotFn snapSlots⟩ base := by
  refine ⟨halloc, hproj, ?_⟩
  intro c hc
  rcases mem_range_toSlotFn hc with rfl | ⟨s, hmem⟩
  · exact projection_forced initFrontier base hproj halloc 0 0
  · exact hax c (List.mem_map.mpr ⟨(s, c), hmem, rfl⟩)

/-- `X = Y(X, Y)` forces the carrier `D` to be a subsingleton (`∀ a b : D, a = b`). -/
theorem subsingleton_of_inconsistent {D : Type _} {interp : Assignment D}
    (hproj : Projects interp) (hh : Holds interp ⟨0, 1, 0, 1⟩) :
    ∀ a b : D, a = b := by
  intro a b
  have h := hh a b
  change interp 0 a b = interp 1 (interp 0 a b) (interp 1 a b) at h
  rw [hproj.first, hproj.second, hproj.second] at h
  exact h

/-- `truth = challenge(X, Y)` on a bounded extension yields pointwise `base truth = base challenge`. -/
theorem proven_holds_base {D : Type _} {initF : Nat} {base final : Assignment D}
    {tr ch : Symbol}
    (halloc : 1 ≤ initF) (hproj : Projects base)
    (hag : AgreesThrough initF base final)
    (htr : tr ≤ initF) (hch : ch ≤ initF)
    (hh : Holds final ⟨tr, ch, 0, 1⟩) :
    ∀ a b : D, base tr a b = base ch a b := by
  have hb : Holds base (symbolEquality tr ch) :=
    holds_of_agrees_bounded hag ⟨htr, hch, Nat.zero_le _, halloc⟩ hh
  exact (symbolEquality_holds_iff base hproj tr ch).mp hb

/-- `falsity = challenge(ca, cb)` on an extension yields binary countermodel operations `g, h`. -/
theorem disproven_holds_base {D : Type _} {initF : Nat} {base final : Assignment D}
    {fa ch ca cb : Symbol}
    (hag : AgreesThrough initF base final)
    (hfa : fa ≤ initF) (hch : ch ≤ initF)
    (hh : Holds final ⟨fa, ch, ca, cb⟩) :
    ∃ g h : BinaryOperation D, ∀ a b : D, base fa a b = base ch (g a b) (h a b) := by
  refine ⟨final ca, final cb, fun a b => ?_⟩
  have h := hh a b
  change final fa a b = final ch (final ca a b) (final cb a b) at h
  rw [hag fa hfa, hag ch hch] at h
  exact h

/-- Append a single instruction step to `List.foldlM InstructionSemantics.step`. -/
theorem foldlM_step_snoc {ops : List Instruction} {op : Instruction}
    {s m t : InstructionSemantics.State}
    (h1 : ops.foldlM InstructionSemantics.step s = some m)
    (h2 : InstructionSemantics.step m op = some t) :
    (ops ++ [op]).foldlM InstructionSemantics.step s = some t := by
  rw [List.foldlM_append, h1]
  simpa [List.foldlM] using h2

/-- A definition-free instruction list yields a `Derives` proof from the snapshot axioms alone,
    and hence a verified `Checking.Certificate`. -/
theorem static_certificate_of_derives {snapSlots : SlotAssoc} {c : Claim}
    (hd : Derives (Checking.basis (snapSlots.map Prod.snd)) c) :
    ∃ cert : Checking.Certificate,
      Checking.accepted (snapSlots.map Prod.snd) cert = true ∧ cert.concl = c :=
  Checking.derives_has_certificate (snapSlots.map Prod.snd) hd

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MicromathKernelHelpers
