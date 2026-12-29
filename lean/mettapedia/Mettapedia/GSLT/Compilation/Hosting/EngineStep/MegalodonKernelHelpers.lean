module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.Languages.Megalodon.KernelModel
public import Mettapedia.Languages.Megalodon.KernelSemanticSoundness
public import Mettapedia.Languages.Megalodon.AuthoredConversion
public import Mettapedia.Languages.Megalodon.AuthoredTheory
public import Mettapedia.Languages.Megalodon.ConvLazyDefAcyclic
public import Mettapedia.Languages.Megalodon.SourceScopeInvariant

/-!
# Total Translation and Scope Helpers for `MegalodonKernel.tcalc`

Provides the kernel-verified infrastructure connecting `TCalcSpec.Term` representations
and `TCalcSpec.Theory.SDerivable` scoped-family derivations of `MegalodonKernel.tcalc`
to `Mettapedia.Languages.Megalodon`:

* **Injective term encodings** (`encTermNat`, `encIdx`, `natToName`, `encName`) mapping
  arbitrary closed `TCalcSpec.Term` names and indices injectively into
  `RuleModuleBindings.UNat` and `RuleModuleBindings.Name`.
* **Single parameterized total translation** (`toTp`, `toTm`, `toPf`) using a unified
  binding stack (`BKind := tp | tm | pf`) and separate free generative-name lists
  (`ds`, `gs`, `hs`) for the three scoped families `D` (`plain-tp`), `G` (`has-type`),
  and `H` (`hyp-prop`), parameterized by `BasePolicy` (`sorted` preserving distinct
  base-type indices for closed `Idx` terms matching the signature declaration
  `(ctor Base 1 :sort Tp :fields (Idx) :abs)`, and `collapsed` collapsing all base-type
  arguments to `.z` for unconditional unsorted consistency).
* **Exact weakening, shifting, variable-opening, and capture-avoiding substitution
  lemmas** (`toTp_open_tp`, `toTm_open_tp`, `toTm_open_tm`, `toPf_open_*`,
  `toTp_subst_tp`, `toTm_subst_tp`, `toTm_subst_tm`). Term substitution preserves
  `tmInst` cleanly on protected (`tmBindClosed`) terms because no free term variable
  occurs inside `TypeLam` or `TypeAll` regions.
* **Protected-fragment equivalence** (`tmProt_iff_sourceProtected`) linking
  `RuleModuleLazyConv.tmProt` directly to `SourceScopeInvariant.Protected`.
* **Context-indexed `SDerivable` soundness** (`sderivable_sound_ctx`), preserving
  `withAssump`, `reset`, `empty`, and cofinite `all` premises without altering
  `RuleFileReader` or `TCalcSpec`.
* **Part 4 normal-form bridge** (`TermIsNf` -> `TmNf m m`), **Part 7a acyclicity
  bridge** (`noReach` -> `¬ DefReachesTm`), **Part 7b transitive support closure**
  for the 9 forward rules (`use/*`, `dep/ax`, `dep/hole`), and **Part 8 strategy
  adequacy bridge** connecting `AuthoredTheory.authored`, `AuthoredConversion`,
  `EvaluationComparison`, `PlainConversion.BetaEtaDeltaConv`, and `ConvLazy`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.Languages.Megalodon
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.PlainConversion

abbrev TTerm := TCalcSpec.Term

/-! ## Elementary injective encodings (`Nat`, `Int`, `String`, `Name`, `Term`) -/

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
  cases x <;> cases y <;> simp only [encInt] at h ⊢ <;> (first | exact congrArg Int.ofNat (by omega) | exact congrArg Int.negSucc (by omega) | omega)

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
          obtain ⟨hxy, hrest⟩ := natPair_inj h
          rw [hxy, ih hrest]

/-- Injective encoding of `String` into `Nat`. -/
def encString (s : String) : Nat :=
  encListNat (s.toList.map Char.toNat)

theorem encString_inj {s₁ s₂ : String} (h : encString s₁ = encString s₂) : s₁ = s₂ := by
  have hmap := encListNat_inj h
  have hchars : s₁.toList = s₂.toList := by
    have go : ∀ (a b : List Char), a.map Char.toNat = b.map Char.toNat → a = b := by
      intro a
      induction a with
      | nil => intro b hb; cases b <;> simp at hb ⊢
      | cons c cs ih =>
          intro b hb
          cases b with
          | nil => simp at hb
          | cons d ds =>
              simp only [List.map_cons, List.cons.injEq] at hb
              have hcd : c = d := by
                have := congrArg Char.ofNat hb.1
                simpa [Char.ofNat_toNat] using this
              rw [hcd, ih ds hb.2]
    exact go s₁.toList s₂.toList hmap
  exact String.ofList_toList (s := s₁) ▸ String.ofList_toList (s := s₂) ▸ congrArg String.ofList hchars

mutual
/-- Total injective encoding of `TCalcSpec.Term` into `Nat`. -/
def encTermNat : TTerm → Nat
  | .app f args => natPair 0 (natPair (encString f) (encTermListNat args))
  | .code n     => natPair 1 (encInt n)
  | .str s      => natPair 2 (encString s)
  | .name k     => natPair 3 k
  | .var k      => natPair 4 k
  | .loc k      => natPair 5 k
  | .fresh k    => natPair 6 k
  | .bvar k     => natPair 7 k
  | .lam b      => natPair 8 (encTermNat b)

/-- Total injective encoding of `List TCalcSpec.Term` into `Nat`. -/
def encTermListNat : List TTerm → Nat
  | [] => 0
  | t :: ts => natPair (encTermNat t) (encTermListNat ts) + 1
end

mutual
theorem encTermNat_inj : ∀ {t₁ t₂ : TTerm}, encTermNat t₁ = encTermNat t₂ → t₁ = t₂
  | .app f₁ a₁, .app f₂ a₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h
      obtain ⟨hf, ha⟩ := natPair_inj hp
      rw [encString_inj hf, encTermListNat_inj ha]
  | .code n₁, .code n₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [encInt_inj hp]
  | .str s₁, .str s₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [encString_inj hp]
  | .name k₁, .name k₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .var k₁, .var k₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .loc k₁, .loc k₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .fresh k₁, .fresh k₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .bvar k₁, .bvar k₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .lam b₁, .lam b₂, h => by
      obtain ⟨_, hp⟩ := natPair_inj h; rw [encTermNat_inj hp]
  | .app _ _, .code _, h | .app _ _, .str _, h | .app _ _, .name _, h
  | .app _ _, .var _, h | .app _ _, .loc _, h | .app _ _, .fresh _, h
  | .app _ _, .bvar _, h | .app _ _, .lam _, h
  | .code _, .app _ _, h | .code _, .str _, h | .code _, .name _, h
  | .code _, .var _, h | .code _, .loc _, h | .code _, .fresh _, h
  | .code _, .bvar _, h | .code _, .lam _, h
  | .str _, .app _ _, h | .str _, .code _, h | .str _, .name _, h
  | .str _, .var _, h | .str _, .loc _, h | .str _, .fresh _, h
  | .str _, .bvar _, h | .str _, .lam _, h
  | .name _, .app _ _, h | .name _, .code _, h | .name _, .str _, h
  | .name _, .var _, h | .name _, .loc _, h | .name _, .fresh _, h
  | .name _, .bvar _, h | .name _, .lam _, h
  | .var _, .app _ _, h | .var _, .code _, h | .var _, .str _, h
  | .var _, .name _, h | .var _, .loc _, h | .var _, .fresh _, h
  | .var _, .bvar _, h | .var _, .lam _, h
  | .loc _, .app _ _, h | .loc _, .code _, h | .loc _, .str _, h
  | .loc _, .name _, h | .loc _, .var _, h | .loc _, .fresh _, h
  | .loc _, .bvar _, h | .loc _, .lam _, h
  | .fresh _, .app _ _, h | .fresh _, .code _, h | .fresh _, .str _, h
  | .fresh _, .name _, h | .fresh _, .var _, h | .fresh _, .loc _, h
  | .fresh _, .bvar _, h | .fresh _, .lam _, h
  | .bvar _, .app _ _, h | .bvar _, .code _, h | .bvar _, .str _, h
  | .bvar _, .name _, h | .bvar _, .var _, h | .bvar _, .loc _, h
  | .bvar _, .fresh _, h | .bvar _, .lam _, h
  | .lam _, .app _ _, h | .lam _, .code _, h | .lam _, .str _, h
  | .lam _, .name _, h | .lam _, .var _, h | .lam _, .loc _, h
  | .lam _, .fresh _, h | .lam _, .bvar _, h => by
      obtain ⟨ht, _⟩ := natPair_inj h; cases ht

theorem encTermListNat_inj : ∀ {xs ys : List TTerm},
    encTermListNat xs = encTermListNat ys → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encTermListNat] at h
  | _ :: _, [], h => by simp [encTermListNat] at h
  | x :: xs, y :: ys, h => by
      simp only [encTermListNat, Nat.add_right_cancel_iff] at h
      obtain ⟨hxy, hrest⟩ := natPair_inj h
      rw [encTermNat_inj hxy, encTermListNat_inj hrest]
end

/-- Bijective encoding of `Nat` into binary `RuleModuleBindings.Name`. -/
def natToName (n : Nat) : Name :=
  if _h : n = 0 then .nil
  else if n % 2 = 1 then .o (natToName ((n - 1) / 2))
  else .i (natToName ((n - 2) / 2))
termination_by n

/-- Inverse decoding from `Name` to `Nat`. -/
def nameToNat : Name → Nat
  | .nil => 0
  | .o r => 2 * nameToNat r + 1
  | .i r => 2 * nameToNat r + 2

theorem nameToNat_natToName (n : Nat) : nameToNat (natToName n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold natToName
      split
      · next h0 => subst h0; rfl
      · next h0 =>
          split
          · next hodd =>
              simp only [nameToNat]
              rw [ih ((n - 1) / 2) (by omega)]
              omega
          · next heven =>
              simp only [nameToNat]
              rw [ih ((n - 2) / 2) (by omega)]
              omega

theorem natToName_inj {a b : Nat} (h : natToName a = natToName b) : a = b := by
  have := congrArg nameToNat h
  rwa [nameToNat_natToName, nameToNat_natToName] at this

/-- Total injective encoding of a `TCalcSpec.Term` into `UNat` (for `Base` and `Prim`). -/
def encIdx (t : TTerm) : UNat := UNat.ofNat (encTermNat t)

theorem encIdx_inj {t₁ t₂ : TTerm} (h : encIdx t₁ = encIdx t₂) : t₁ = t₂ := by
  apply encTermNat_inj
  have := congrArg UNat.toNat h
  simpa [encIdx, UNat.toNat_ofNat] using this

/-- Total injective encoding of a `TCalcSpec.Term` into `Name` (for `Named` and `Known`). -/
def encName (t : TTerm) : Name := natToName (encTermNat t)

theorem encName_inj {t₁ t₂ : TTerm} (h : encName t₁ = encName t₂) : t₁ = t₂ :=
  encTermNat_inj (natToName_inj h)

/-- Convert a binary `Name` to a canonical `String` for `MathdataKernel`. -/
def nameToString : Name → String
  | .nil => ""
  | .o r => "0" ++ nameToString r
  | .i r => "1" ++ nameToString r

/-- Total isomorphism mapping `RuleModuleBindings.Tp` to `MathdataKernel.Tp`. -/
def toMathdataTp : Tp → MathdataKernel.Tp
  | .var i => .var i.toNat
  | .prop => .prop
  | .base i => .base i.toNat
  | .arr a b => .arr (toMathdataTp a) (toMathdataTp b)
  | .all a => .all (toMathdataTp a)

/-- Total isomorphism mapping `RuleModuleBindings.Tm` to `MathdataKernel.Tm`. -/
def toMathdataTm : Tm → MathdataKernel.Tm
  | .db i => .db i.toNat
  | .named n => .named (nameToString n)
  | .prim i => .prim i.toNat
  | .app f x => .app (toMathdataTm f) (toMathdataTm x)
  | .lam a b => .lam (toMathdataTp a) (toMathdataTm b)
  | .imp p q => .imp (toMathdataTm p) (toMathdataTm q)
  | .all a b => .all (toMathdataTp a) (toMathdataTm b)
  | .typeApp f a => .typeApp (toMathdataTm f) (toMathdataTp a)
  | .typeLam b => .typeLam (toMathdataTm b)
  | .typeAll b => .typeAll (toMathdataTm b)

theorem tmFv_le_iff_scoped (d : Nat) (m : Tm) :
    tmFv m ≤ d ↔ SourceScopeInvariant.Scoped d (toMathdataTm m) := by
  induction m generalizing d with
  | db i => simp [tmFv, toMathdataTm, SourceScopeInvariant.Scoped]
  | named _ | prim _ => simp [tmFv, toMathdataTm, SourceScopeInvariant.Scoped]
  | app f x ihf ihx =>
      simp only [tmFv, Nat.max_le, toMathdataTm, SourceScopeInvariant.Scoped, ihf, ihx]
  | imp p q ihp ihq =>
      simp only [tmFv, Nat.max_le, toMathdataTm, SourceScopeInvariant.Scoped, ihp, ihq]
  | lam _ b ih | all _ b ih =>
      simp only [tmFv, toMathdataTm, SourceScopeInvariant.Scoped, ← ih]
      omega
  | typeApp f _ ih | typeLam b ih | typeAll b ih =>
      exact ih d

/-- `RuleModuleLazyConv.tmProt` coincides exactly with `SourceScopeInvariant.Protected`. -/
theorem tmProt_iff_sourceProtected (m : Tm) :
    tmProt m = true ↔ SourceScopeInvariant.Protected (toMathdataTm m) := by
  induction m with
  | db _ | named _ | prim _ => simp [tmProt, toMathdataTm, SourceScopeInvariant.Protected]
  | app f x ihf ihx =>
      simp [tmProt, toMathdataTm, SourceScopeInvariant.Protected, ihf, ihx]
  | imp p q ihp ihq =>
      simp [tmProt, toMathdataTm, SourceScopeInvariant.Protected, ihp, ihq]
  | lam _ b ih | all _ b ih =>
      simp [tmProt, toMathdataTm, SourceScopeInvariant.Protected, ih]
  | typeApp f _ ih | typeLam b ih | typeAll b ih =>
      simp only [tmProt, Bool.and_eq_true, beq_iff_eq, toMathdataTm,
        SourceScopeInvariant.Protected, ih, ← tmFv_le_iff_scoped, Nat.le_zero]

/-! ## Locally-closed substitution, renaming, and `hoSW` laws -/

/-- Closed ground index/name term: no loose `.bvar`, no unknowns, and no generative `.name`s. -/
def isGroundIdx (t : TTerm) : Bool :=
  locallyClosed 0 t && noMeta t && (namesOf t).isEmpty

/-- Single-variable instantiation map at binder depth `d` for a locally closed term `u`. -/
def hoInstMap (d : Nat) (u : TTerm) (j : Nat) : TTerm :=
  if j < d then .bvar j
  else if j = d then u
  else .bvar (j - 1)

theorem hoInstMap_zero (u : TTerm) (j : Nat) :
    hoInstMap 0 u j = hoBetaMap 0 [u] j := by
  cases j with
  | zero => simp [hoInstMap, hoBetaMap]
  | succ m => simp [hoInstMap, hoBetaMap]

mutual
theorem hoSubst_congr {S₁ S₂ : Nat → TTerm} (h : ∀ i, S₁ i = S₂ i) :
    ∀ t : TTerm, hoSubst S₁ t = hoSubst S₂ t
  | .bvar i => h i
  | .lam b => by
      simp only [hoSubst]
      congr 1
      apply hoSubst_congr
      intro j
      cases j with
      | zero => rfl
      | succ m => simp [hoUpS, h m]
  | .app f args => by
      simp only [hoSubst]
      congr 1
      exact hoSubstList_congr h args
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoSubstList_congr {S₁ S₂ : Nat → TTerm} (h : ∀ i, S₁ i = S₂ i) :
    ∀ ts : List TTerm, hoSubstList S₁ ts = hoSubstList S₂ ts
  | [] => rfl
  | t :: ts => by
      simp [hoSubstList, hoSubst_congr h t, hoSubstList_congr h ts]
end

mutual
theorem hoRen_of_locallyClosed {d : Nat} {F : Nat → Nat} (hF : ∀ i < d, F i = i) :
    ∀ t : TTerm, locallyClosed d t = true → hoRen F t = t
  | .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp [hoRen, hF i h]
  | .lam b, h => by
      simp only [hoRen]
      congr 1
      apply hoRen_of_locallyClosed (d := d + 1)
      · intro j hj
        cases j with
        | zero => rfl
        | succ m => simp [hoUp, hF m (by omega)]
      · exact h
  | .app f args, h => by
      simp only [hoRen]
      congr 1
      exact hoRenList_of_locallyClosed hF args h
  | .code _, _ | .str _, _ | .name _, _ | .var _, _ | .loc _, _ | .fresh _, _ => rfl

theorem hoRenList_of_locallyClosed {d : Nat} {F : Nat → Nat} (hF : ∀ i < d, F i = i) :
    ∀ ts : List TTerm, locallyClosedList d ts = true → hoRenList F ts = ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp [hoRenList, hoRen_of_locallyClosed hF t h.1, hoRenList_of_locallyClosed hF ts h.2]
end

mutual
theorem hoSubst_of_locallyClosed {d : Nat} {S : Nat → TTerm} (hS : ∀ i < d, S i = .bvar i) :
    ∀ t : TTerm, locallyClosed d t = true → hoSubst S t = t
  | .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h
      simp [hoSubst, hS i h]
  | .lam b, h => by
      simp only [hoSubst]
      congr 1
      apply hoSubst_of_locallyClosed (d := d + 1)
      · intro j hj
        cases j with
        | zero => rfl
        | succ m => simp [hoUpS, hS m (by omega), hoRen]
      · exact h
  | .app f args, h => by
      simp only [hoSubst]
      congr 1
      exact hoSubstList_of_locallyClosed hS args h
  | .code _, _ | .str _, _ | .name _, _ | .var _, _ | .loc _, _ | .fresh _, _ => rfl

theorem hoSubstList_of_locallyClosed {d : Nat} {S : Nat → TTerm} (hS : ∀ i < d, S i = .bvar i) :
    ∀ ts : List TTerm, locallyClosedList d ts = true → hoSubstList S ts = ts
  | [], _ => rfl
  | t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp [hoSubstList, hoSubst_of_locallyClosed hS t h.1, hoSubstList_of_locallyClosed hS ts h.2]
end

theorem hoSubst_closed0 {S : Nat → TTerm} {t : TTerm} (h : locallyClosed 0 t = true) :
    hoSubst S t = t :=
  hoSubst_of_locallyClosed (fun _ hi => absurd hi (Nat.not_lt_zero _)) t h

theorem hoUpS_hoInstMap {d : Nat} {u : TTerm} (hu : locallyClosed 0 u = true) (j : Nat) :
    hoUpS (hoInstMap d u) j = hoInstMap (d + 1) u j := by
  cases j with
  | zero => simp [hoUpS, hoInstMap]
  | succ i =>
      simp only [hoUpS, hoInstMap]
      by_cases h1 : i < d
      · have h1' : i + 1 < d + 1 := by omega
        simp [h1, h1', hoRen]
      · by_cases h2 : i = d
        · subst h2
          simp [hoRen_of_locallyClosed (fun _ h => absurd h (Nat.not_lt_zero _)) u hu]
        · have h1' : ¬ (i + 1 < d + 1) := by omega
          have h2' : ¬ (i + 1 = d + 1) := by omega
          have hsub : i - 1 + 1 = i := by omega
          simp [h1, h2, h1', hoRen, hsub]

theorem hoSubst_lam_hoInstMap {d : Nat} {u : TTerm} (hu : locallyClosed 0 u = true) (b : TTerm) :
    hoSubst (hoInstMap d u) (.lam b) = .lam (hoSubst (hoInstMap (d + 1) u) b) := by
  simp only [hoSubst]
  congr 1
  exact hoSubst_congr (hoUpS_hoInstMap hu) b

theorem locallyClosed_freshAtom (k : Nat) : locallyClosed 0 (freshAtom k) = true := rfl

mutual
theorem isGroundIdx_of_subst_fresh (k : Nat) :
    ∀ (d c : Nat) (t : TTerm),
      locallyClosed c (hoSubst (hoInstMap (c + d) (freshAtom k)) t) = true →
      noMeta (hoSubst (hoInstMap (c + d) (freshAtom k)) t) = true →
      (namesOf (hoSubst (hoInstMap (c + d) (freshAtom k)) t)).isEmpty = true →
      locallyClosed c t = true ∧ noMeta t = true ∧ (namesOf t).isEmpty = true
  | d, c, .bvar i, hlc, _, hnm => by
      simp only [hoSubst, hoInstMap] at hlc hnm
      by_cases h1 : i < c + d
      · simp only [h1, ↓reduceIte, locallyClosed, decide_eq_true_eq] at hlc
        simp [locallyClosed, noMeta, namesOf, hlc]
      · by_cases h2 : i = c + d
        · simp [h2, freshAtom, namesOf, namesOfList] at hnm
        · simp only [h1, h2, ↓reduceIte, locallyClosed, decide_eq_true_eq] at hlc
          omega
  | d, c, .lam b, hlc, hmt, hnm => by
      rw [hoSubst_lam_hoInstMap (locallyClosed_freshAtom k)] at hlc hmt hnm
      have heq : c + d + 1 = (c + 1) + d := by omega
      rw [heq] at hlc hmt hnm
      exact isGroundIdx_of_subst_fresh k d (c + 1) b hlc hmt hnm
  | d, c, .app _ args, hlc, hmt, hnm => by
      exact isGroundIdxList_of_subst_fresh k d c args hlc hmt hnm
  | _, _, .code _, hlc, hmt, hnm | _, _, .str _, hlc, hmt, hnm
  | _, _, .name _, hlc, hmt, hnm | _, _, .var _, hlc, hmt, hnm
  | _, _, .loc _, hlc, hmt, hnm | _, _, .fresh _, hlc, hmt, hnm => ⟨hlc, hmt, hnm⟩

theorem isGroundIdxList_of_subst_fresh (k : Nat) :
    ∀ (d c : Nat) (ts : List TTerm),
      locallyClosedList c (hoSubstList (hoInstMap (c + d) (freshAtom k)) ts) = true →
      noMetaList (hoSubstList (hoInstMap (c + d) (freshAtom k)) ts) = true →
      (namesOfList (hoSubstList (hoInstMap (c + d) (freshAtom k)) ts)).isEmpty = true →
      locallyClosedList c ts = true ∧ noMetaList ts = true ∧ (namesOfList ts).isEmpty = true
  | _, _, [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | d, c, t :: ts, hlc, hmt, hnm => by
      simp only [hoSubstList, locallyClosedList, noMetaList, namesOfList,
        Bool.and_eq_true, List.isEmpty_append] at hlc hmt hnm ⊢
      have ht := isGroundIdx_of_subst_fresh k d c t hlc.1 hmt.1 hnm.1
      have hts := isGroundIdxList_of_subst_fresh k d c ts hlc.2 hmt.2 hnm.2
      exact ⟨⟨ht.1, hts.1⟩, ⟨ht.2.1, hts.2.1⟩, ⟨ht.2.2, hts.2.2⟩⟩
end

theorem isGroundIdx_subst_fresh_iff (k d : Nat) (t : TTerm) :
    isGroundIdx (hoSubst (hoInstMap d (freshAtom k)) t) = isGroundIdx t := by
  cases hg : isGroundIdx t with
  | true =>
      have hlc : locallyClosed 0 t = true := by
        simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
      rw [hoSubst_closed0 hlc, hg]
  | false =>
      cases hg' : isGroundIdx (hoSubst (hoInstMap d (freshAtom k)) t) with
      | false => rfl
      | true =>
          simp only [isGroundIdx, Bool.and_eq_true] at hg'
          have h0 := isGroundIdx_of_subst_fresh k d 0 t
            (by simpa using hg'.1.1) (by simpa using hg'.1.2) (by simpa using hg'.2)
          have : isGroundIdx t = true := by
            simp [isGroundIdx, h0.1, h0.2.1, h0.2.2]
          rw [this] at hg; cases hg

theorem hoSW_app_ne (τ : HOSolution) (f : String) (hf : f ≠ "@apply") (args : List TTerm) :
    hoSW τ 0 (.app f args) = .app f (args.map (hoSW τ 0)) := by
  simp [hoSW, hoSWAppFrom, hf, hoSWList_eq_map]

theorem hoSW_app_ite (τ : HOSolution) (f : String) (args : List TTerm) :
    hoSW τ 0 (.app f args) =
      if f == "@apply" then hoSWAppFrom τ 0 "@apply" args (hoSWList τ 0 args)
      else .app f (args.map (hoSW τ 0)) := by
  by_cases h : f = "@apply"
  · subst h; simp [hoSW]
  · simp [beq_false_of_ne h, hoSW_app_ne τ f h]

theorem hoSW_lam (τ : HOSolution) (b : TTerm) :
    hoSW τ 0 (.lam b) = .lam (hoSW τ 1 b) := rfl

theorem hoSW_loc_of_some {τ : HOSolution} {i : Nat} {v : TTerm} (h : τ (.vLocal i) = some v) :
    hoSW τ 0 (.loc i) = v := by
  simp [hoSW, hoSWKey, h, hoLift]

theorem hoSW_loc_upd_eq (τ : HOSolution) (x : Nat) (v : TTerm) :
    hoSW (updLoc τ x v) 0 (.loc x) = v := by
  apply hoSW_loc_of_some; simp [updLoc]

theorem hoSW_loc_upd_ne {τ : HOSolution} {x i : Nat} (hne : i ≠ x) (v : TTerm) :
    updLoc τ x v (.vLocal i) = τ (.vLocal i) := by
  have hb : (VarKey.vLocal i == VarKey.vLocal x) = false := by
    cases h : (VarKey.vLocal i == VarKey.vLocal x)
    · rfl
    · simp only [beq_iff_eq] at h; cases h; exact absurd rfl hne
  simp [updLoc, hb]

theorem hoSWAppFrom_beta1 {τ : HOSolution} {i : Nat} {body arg : TTerm}
    (h : τ (.vLocal i) = some (.lam body)) :
    hoSWAppFrom τ 0 "@apply" [.loc i, arg] (hoSWList τ 0 [.loc i, arg]) =
      hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body := by
  change hoSW τ 0 (.app "@apply" [.loc i, arg]) = _
  rw [hoSW_beta1 h]
  exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body

theorem hoSW_apply1_cases {τ : HOSolution} {i : Nat} {v arg : TTerm}
    (h : τ (.vLocal i) = some v) :
    (∃ body, v = .lam body ∧
      hoSW τ 0 (.app "@apply" [.loc i, arg]) = hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body) ∨
    (∃ hd, hoSW τ 0 (.app "@apply" [.loc i, arg]) = .app "@apply" [hd, hoSW τ 0 arg]) := by
  cases v with
  | lam body =>
      exact Or.inl ⟨body, rfl, by
        rw [hoSW_beta1 h]; exact hoSubst_congr (fun j => (hoInstMap_zero _ j).symm) body⟩
  | app f args =>
      exact Or.inr ⟨hoLift 0 (.app f args), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | code n =>
      exact Or.inr ⟨hoLift 0 (.code n), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | str s =>
      exact Or.inr ⟨hoLift 0 (.str s), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | name k =>
      exact Or.inr ⟨hoLift 0 (.name k), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | var k =>
      exact Or.inr ⟨hoLift 0 (.var k), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | loc k =>
      exact Or.inr ⟨hoLift 0 (.loc k), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | fresh k =>
      exact Or.inr ⟨hoLift 0 (.fresh k), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩
  | bvar k =>
      exact Or.inr ⟨hoLift 0 (.bvar k), by
        simp [hoSW, hoSWList, hoSWAppFrom, hoKeyOf, hoSWApply, h, hoPeel]⟩

theorem hoSW_eta_lam_of_some {τ : HOSolution} {i : Nat} {body : TTerm}
    (h : τ (.vLocal i) = some (.lam body)) :
    hoSW τ 1 (.app "@apply" [.loc i, .bvar 0]) = body := by
  have := hoSW_eta_lam h
  simp only [hoSW] at this
  injection this

/-! ## Binding stack and free-name lookup -/

/-- Binder sort in a unified `TCalcSpec.Term.lam` stack. -/
inductive BKind where
  | tp
  | tm
  | pf
  deriving DecidableEq, Repr

/-- Count enclosing binders of sort `k`. -/
def countKind (k : BKind) : List BKind → Nat
  | [] => 0
  | b :: bs => (if b == k then 1 else 0) + countKind k bs

theorem countKind_append (k : BKind) (a b : List BKind) :
    countKind k (a ++ b) = countKind k a + countKind k b := by
  induction a with
  | nil => simp [countKind]
  | cons x xs ih => simp only [List.cons_append, countKind, ih]; omega

/-- Look up unified de Bruijn index `i` as a sorted de Bruijn index of sort `k`. -/
def lookupBVar (k : BKind) : List BKind → Nat → Option Nat
  | [], _ => none
  | b :: _, 0 => if b == k then some 0 else none
  | b :: bs, i + 1 =>
      (lookupBVar k bs i).map (fun c => (if b == k then 1 else 0) + c)

theorem lookupBVar_lt {k : BKind} {bs : List BKind} {i c : Nat}
    (h : lookupBVar k bs i = some c) : c < countKind k bs := by
  induction bs generalizing i c with
  | nil => cases h
  | cons b bs ih =>
      cases i with
      | zero =>
          simp only [lookupBVar] at h
          split at h
          · next heq => cases h; simp [countKind, heq]
          · cases h
      | succ j =>
          simp only [lookupBVar, Option.map_eq_some_iff] at h
          obtain ⟨c0, hc0, rfl⟩ := h
          have := ih hc0
          simp only [countKind]; omega

theorem lookupBVar_append_lt (k : BKind) (pre suf : List BKind) {i : Nat} (hi : i < pre.length) :
    lookupBVar k (pre ++ suf) i = lookupBVar k pre i := by
  induction pre generalizing i with
  | nil => cases hi
  | cons b bs ih =>
      cases i with
      | zero => rfl
      | succ j =>
          simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi
          simp only [List.cons_append, lookupBVar, ih hi]

theorem lookupBVar_append_eq (k k0 : BKind) (pre : List BKind) :
    lookupBVar k (pre ++ [k0]) pre.length =
      if k0 == k then some (countKind k pre) else none := by
  induction pre with
  | nil => simp [lookupBVar, countKind]
  | cons b bs ih =>
      simp only [List.cons_append, List.length_cons, lookupBVar, ih, countKind]
      split <;> simp

/-- First position of generative name `x` in a list (most recently opened first). -/
def idxOf? (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if y == x then some 0 else (idxOf? x ys).map (· + 1)

theorem idxOf?_lt {x : Nat} {xs : List Nat} {p : Nat} (h : idxOf? x xs = some p) :
    p < xs.length := by
  induction xs generalizing p with
  | nil => cases h
  | cons y ys ih =>
      simp only [idxOf?] at h
      split at h
      · cases h; simp
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨q, hq, rfl⟩ := h
        have := ih hq; simp; omega

theorem idxOf?_mem {x : Nat} {xs : List Nat} {p : Nat} (h : idxOf? x xs = some p) : x ∈ xs := by
  induction xs generalizing p with
  | nil => cases h
  | cons y ys ih =>
      simp only [idxOf?] at h
      split at h
      · next heq => simp only [beq_iff_eq] at heq; subst heq; exact List.mem_cons_self
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨q, hq, _⟩ := h
        exact List.mem_cons_of_mem _ (ih hq)

theorem idxOf?_cons_eq (x : Nat) (xs : List Nat) : idxOf? x (x :: xs) = some 0 := by
  simp [idxOf?]

theorem idxOf?_cons_ne {x y : Nat} (hne : x ≠ y) (xs : List Nat) :
    idxOf? x (y :: xs) = (idxOf? x xs).map (· + 1) := by
  have hb : (y == x) = false := beq_false_of_ne (Ne.symm hne)
  simp [idxOf?, hb]

theorem idxOf?_append_left {x : Nat} {xs ys : List Nat} {p : Nat}
    (h : idxOf? x xs = some p) : idxOf? x (xs ++ ys) = some p := by
  induction xs generalizing p with
  | nil => cases h
  | cons z zs ih =>
      simp only [List.cons_append, idxOf?] at h ⊢
      split at h
      · next heq => simp [heq, h]
      · next hne =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨q, hq, rfl⟩ := h
          simp [hne, ih hq]

/-! ## Single parameterized total translation (`toTp`, `toTm`, `toPf`) -/

/-- Policy for translating `(Base i)`:
* `sorted` enforces the signature declaration `(ctor Base 1 :sort Tp :fields (Idx) :abs)` by
  requiring `isGroundIdx i = true` and mapping distinct `i` injectively via `encIdx i`.
* `collapsed` accepts arbitrary unsorted `i` and collapses every base type to `.base .z`,
  used for unconditional unsorted consistency over raw `RuleFileReader.PaperTheory`. -/
inductive BasePolicy where
  | sorted
  | collapsed
  deriving DecidableEq, Repr

def BasePolicy.baseOk : BasePolicy → TTerm → Bool
  | .sorted, i => isGroundIdx i
  | .collapsed, _ => true

def BasePolicy.baseIdx : BasePolicy → TTerm → UNat
  | .sorted, i => encIdx i
  | .collapsed, _ => .z

theorem BasePolicy.baseOk_subst_fresh (bp : BasePolicy) (k d : Nat) (i : TTerm) :
    bp.baseOk (hoSubst (hoInstMap d (freshAtom k)) i) = bp.baseOk i := by
  cases bp with
  | sorted => exact isGroundIdx_subst_fresh_iff k d i
  | collapsed => rfl

theorem BasePolicy.baseIdx_subst_of_ok (bp : BasePolicy) {S : Nat → TTerm} {i : TTerm}
    (hok : bp.baseOk i = true) :
    bp.baseOk (hoSubst S i) = true ∧ bp.baseIdx (hoSubst S i) = bp.baseIdx i := by
  cases bp with
  | sorted =>
      have hlc : locallyClosed 0 i = true := by
        simp only [BasePolicy.baseOk, isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
      rw [hoSubst_closed0 hlc]
      exact ⟨hok, rfl⟩
  | collapsed => exact ⟨rfl, rfl⟩

/-- Total translation from `TCalcSpec.Term` to `RuleModuleBindings.Tp`. -/
def toTp (bp : BasePolicy) (bs : List BKind) (ds : List Nat) (t : TTerm) : Option Tp :=
  match t with
  | .bvar i => (lookupBVar .tp bs i).map (fun c => .var (UNat.ofNat c))
  | .app f args =>
      match f, args with
      | "fv", [.app "lv" [.name k]] =>
          (idxOf? k ds).map (fun p => .var (UNat.ofNat (countKind .tp bs + p)))
      | "Prop", [] => some .prop
      | "Base", [i] => if bp.baseOk i then some (.base (bp.baseIdx i)) else none
      | "Arr", [a, b] =>
          match toTp bp bs ds a, toTp bp bs ds b with
          | some a', some b' => some (.arr a' b')
          | _, _ => none
      | "Forall", [.lam b] => (toTp bp (.tp :: bs) ds b).map .all
      | _, _ => none
  | _ => none
termination_by termDepth t
decreasing_by all_goals (simp only [termDepth, termDepthList]; omega)

/-- Total translation from `TCalcSpec.Term` to `RuleModuleBindings.Tm`. -/
def toTm (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (t : TTerm) : Option Tm :=
  match t with
  | .bvar i => (lookupBVar .tm bs i).map (fun c => .db (UNat.ofNat c))
  | .app f args =>
      match f, args with
      | "fv", [.app "lv" [.name k]] =>
          (idxOf? k gs).map (fun p => .db (UNat.ofNat (countKind .tm bs + p)))
      | "Prim", [i] => if isGroundIdx i then some (.prim (encIdx i)) else none
      | "Named", [c] => if isGroundIdx c then some (.named (encName c)) else none
      | "App", [fn, u] =>
          match toTm bp bs ds gs fn, toTm bp bs ds gs u with
          | some f', some u' => some (.app f' u')
          | _, _ => none
      | "Lam", [a, .lam b] =>
          match toTp bp bs ds a, toTm bp (.tm :: bs) ds gs b with
          | some a', some b' => some (.lam a' b')
          | _, _ => none
      | "Imp", [p, q] =>
          match toTm bp bs ds gs p, toTm bp bs ds gs q with
          | some p', some q' => some (.imp p' q')
          | _, _ => none
      | "All", [a, .lam b] =>
          match toTp bp bs ds a, toTm bp (.tm :: bs) ds gs b with
          | some a', some b' => some (.all a' b')
          | _, _ => none
      | "TypeApp", [fn, a] =>
          match toTm bp bs ds gs fn, toTp bp bs ds a with
          | some f', some a' => some (.typeApp f' a')
          | _, _ => none
      | "TypeLam", [.lam b] => (toTm bp (.tp :: bs) ds gs b).map .typeLam
      | "TypeAll", [.lam b] => (toTm bp (.tp :: bs) ds gs b).map .typeAll
      | _, _ => none
  | _ => none
termination_by termDepth t
decreasing_by all_goals (simp only [termDepth, termDepthList]; omega)

/-- Total translation from `TCalcSpec.Term` to `RuleModuleLazyConv.Pf`. -/
def toPf (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (t : TTerm) : Option Pf :=
  match t with
  | .app f args =>
      match f, args with
      | "Hyp", [.bvar i] => (lookupBVar .pf bs i).map (fun c => .hyp (UNat.ofNat c))
      | "Hyp", [.app "fv" [.app "lv" [.name k]]] =>
          (idxOf? k hs).map (fun p => .hyp (UNat.ofNat (countKind .pf bs + p)))
      | "Known", [k] => if isGroundIdx k then some (.known (encName k)) else none
      | "TermApp", [d, u] =>
          match toPf bp bs ds gs hs d, toTm bp bs ds gs u with
          | some d', some u' => some (.termApp d' u')
          | _, _ => none
      | "ProofApp", [d, e] =>
          match toPf bp bs ds gs hs d, toPf bp bs ds gs hs e with
          | some d', some e' => some (.proofApp d' e')
          | _, _ => none
      | "ProofLam", [p, .lam d] =>
          match toTm bp bs ds gs p, toPf bp (.pf :: bs) ds gs hs d with
          | some p', some d' => some (.proofLam p' d')
          | _, _ => none
      | "TermLam", [a, .lam d] =>
          match toTp bp bs ds a, toPf bp (.tm :: bs) ds gs hs d with
          | some a', some d' => some (.termLam a' d')
          | _, _ => none
      | "PfTypeApp", [d, a] =>
          match toPf bp bs ds gs hs d, toTp bp bs ds a with
          | some d', some a' => some (.typeApp d' a')
          | _, _ => none
      | "PfTypeLam", [.lam d] => (toPf bp (.tp :: bs) ds gs hs d).map .typeLam
      | _, _ => none
  | _ => none
termination_by termDepth t
decreasing_by all_goals (simp only [termDepth, termDepthList]; omega)

theorem toTp_apply_none (bp : BasePolicy) (bs : List BKind) (ds : List Nat) (args : List TTerm) :
    toTp bp bs ds (.app "@apply" args) = none := by
  unfold toTp; rfl

theorem toTm_apply_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (args : List TTerm) :
    toTm bp bs ds gs (.app "@apply" args) = none := by
  unfold toTm; rfl

theorem toPf_apply_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (args : List TTerm) :
    toPf bp bs ds gs hs (.app "@apply" args) = none := by
  unfold toPf; rfl

theorem hoSW_apply1_lam_of_toTp {bp : BasePolicy} {bs : List BKind} {ds : List Nat}
    {τ : HOSolution} {i : Nat} {v arg : TTerm} {a : Tp}
    (hv : τ (.vLocal i) = some v)
    (ht : toTp bp bs ds (hoSW τ 0 (.app "@apply" [.loc i, arg])) = some a) :
    ∃ body, v = .lam body ∧
      hoSW τ 0 (.app "@apply" [.loc i, arg]) = hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body := by
  rcases hoSW_apply1_cases (arg := arg) hv with h | ⟨hd, hne⟩
  · exact h
  · rw [hne, toTp_apply_none] at ht; cases ht

theorem hoSW_apply1_lam_of_toTm {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}
    {τ : HOSolution} {i : Nat} {v arg : TTerm} {m : Tm}
    (hv : τ (.vLocal i) = some v)
    (ht : toTm bp bs ds gs (hoSW τ 0 (.app "@apply" [.loc i, arg])) = some m) :
    ∃ body, v = .lam body ∧
      hoSW τ 0 (.app "@apply" [.loc i, arg]) = hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body := by
  rcases hoSW_apply1_cases (arg := arg) hv with h | ⟨hd, hne⟩
  · exact h
  · rw [hne, toTm_apply_none] at ht; cases ht

theorem hoSW_apply1_lam_of_toPf {bp : BasePolicy} {bs : List BKind} {ds gs hs : List Nat}
    {τ : HOSolution} {i : Nat} {v arg : TTerm} {d : Pf}
    (hv : τ (.vLocal i) = some v)
    (ht : toPf bp bs ds gs hs (hoSW τ 0 (.app "@apply" [.loc i, arg])) = some d) :
    ∃ body, v = .lam body ∧
      hoSW τ 0 (.app "@apply" [.loc i, arg]) = hoSubst (hoInstMap 0 (hoSW τ 0 arg)) body := by
  rcases hoSW_apply1_cases (arg := arg) hv with h | ⟨hd, hne⟩
  · exact h
  · rw [hne, toPf_apply_none] at ht; cases ht

/-! ## Bounds, weakening, and shifting lemmas -/

theorem toTp_ftv_le (bp : BasePolicy) : ∀ (t : TTerm) (bs : List BKind) (ds : List Nat) (a : Tp),
    toTp bp bs ds t = some a → tpFtv a ≤ countKind .tp bs + ds.length
  | .bvar i, bs, ds, a, h => by
      simp only [toTp, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have := lookupBVar_lt hc
      simp only [tpFtv, UNat.toNat_ofNat]; omega
  | .app _ _, bs, ds, a, h => by
      unfold toTp at h
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          have := idxOf?_lt hp
          simp only [tpFtv, UNat.toNat_ofNat]; omega
      · cases h; simp [tpFtv]
      · split at h
        · cases h; simp [tpFtv]
        · cases h
      · next x y =>
          cases hx : toTp bp bs ds x <;> cases hy : toTp bp bs ds y <;> simp_all
          subst a
          have := toTp_ftv_le bp x bs ds _ hx
          have := toTp_ftv_le bp y bs ds _ hy
          simp only [tpFtv]; omega
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have := toTp_ftv_le bp b (.tp :: bs) ds b' hb'
          simp only [countKind, beq_self_eq_true, ↓reduceIte] at this
          simp only [tpFtv]; omega
      · cases h
  | .code _, _, _, _, h | .str _, _, _, _, h | .name _, _, _, _, h
  | .var _, _, _, _, h | .loc _, _, _, _, h | .fresh _, _, _, _, h
  | .lam _, _, _, _, h => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_fv_le (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds gs : List Nat) (m : Tm),
      toTm bp bs ds gs t = some m → tmFv m ≤ countKind .tm bs + gs.length
  | .bvar i, bs, ds, gs, m, h => by
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have := lookupBVar_lt hc
      simp only [tmFv, UNat.toNat_ofNat]; omega
  | .app f args, bs, ds, gs, m, h => by
      unfold toTm at h
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          have := idxOf?_lt hp
          simp only [tmFv, UNat.toNat_ofNat]; omega
      · next i => split at h <;> cases h; simp [tmFv]
      · next c => split at h <;> cases h; simp [tmFv]
      · next fn u =>
          cases hf : toTm bp bs ds gs fn <;> cases hu : toTm bp bs ds gs u <;> simp_all
          subst m
          have h1 := toTm_fv_le bp fn bs ds gs _ hf
          have h2 := toTm_fv_le bp u bs ds gs _ hu
          simp only [tmFv]; omega
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          subst m
          have h1 := toTm_fv_le bp b (.tm :: bs) ds gs _ hb
          simp only [countKind, beq_self_eq_true, ↓reduceIte] at h1
          simp only [tmFv]; omega
      · next p q =>
          cases hp : toTm bp bs ds gs p <;> cases hq : toTm bp bs ds gs q <;> simp_all
          subst m
          have h1 := toTm_fv_le bp p bs ds gs _ hp
          have h2 := toTm_fv_le bp q bs ds gs _ hq
          simp only [tmFv]; omega
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          subst m
          have h1 := toTm_fv_le bp b (.tm :: bs) ds gs _ hb
          simp only [countKind, beq_self_eq_true, ↓reduceIte] at h1
          simp only [tmFv]; omega
      · next fn a =>
          cases hf : toTm bp bs ds gs fn <;> cases ha : toTp bp bs ds a <;> simp_all
          subst m
          simpa [tmFv] using toTm_fv_le bp fn bs ds gs _ hf
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have h1 := toTm_fv_le bp b (.tp :: bs) ds gs b' hb'
          simpa [tmFv, countKind] using h1
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have h1 := toTm_fv_le bp b (.tp :: bs) ds gs b' hb'
          simpa [tmFv, countKind] using h1
      · cases h
  | .code _, _, _, _, _, h | .str _, _, _, _, _, h | .name _, _, _, _, _, h
  | .var _, _, _, _, _, h | .loc _, _, _, _, _, h | .fresh _, _, _, _, _, h
  | .lam _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTp_weaken_append (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds ds' : List Nat) (a : Tp),
      toTp bp bs ds t = some a → toTp bp bs (ds ++ ds') t = some a
  | .bvar _, _, _, _, _, h => by simpa [toTp] using h
  | .app f args, bs, ds, ds', a, h => by
      unfold toTp at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          simp [idxOf?_append_left hp]
      · exact h
      · exact h
      · next x y =>
          cases hx : toTp bp bs ds x <;> cases hy : toTp bp bs ds y <;> simp_all
          cases h; simp [toTp_weaken_append bp x bs ds ds' _ hx, toTp_weaken_append bp y bs ds ds' _ hy]
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp [toTp_weaken_append bp b (.tp :: bs) ds ds' b' hb']
      · cases h
  | .code _, _, _, _, _, h | .str _, _, _, _, _, h | .name _, _, _, _, _, h
  | .var _, _, _, _, _, h | .loc _, _, _, _, _, h | .fresh _, _, _, _, _, h
  | .lam _, _, _, _, _, h => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_weaken_append_g (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds gs gs' : List Nat) (m : Tm),
      toTm bp bs ds gs t = some m → toTm bp bs ds (gs ++ gs') t = some m
  | .bvar _, _, _, _, _, _, h => by simpa [toTm] using h
  | .app f args, bs, ds, gs, gs', m, h => by
      unfold toTm at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          simp [idxOf?_append_left hp]
      · exact h
      · exact h
      · next fn u =>
          cases hf : toTm bp bs ds gs fn <;> cases hu : toTm bp bs ds gs u <;> simp_all
          cases h; simp [toTm_weaken_append_g bp fn bs ds gs gs' _ hf, toTm_weaken_append_g bp u bs ds gs gs' _ hu]
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          cases h; simp [toTm_weaken_append_g bp b (.tm :: bs) ds gs gs' _ hb]
      · next p q =>
          cases hp : toTm bp bs ds gs p <;> cases hq : toTm bp bs ds gs q <;> simp_all
          cases h; simp [toTm_weaken_append_g bp p bs ds gs gs' _ hp, toTm_weaken_append_g bp q bs ds gs gs' _ hq]
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          cases h; simp [toTm_weaken_append_g bp b (.tm :: bs) ds gs gs' _ hb]
      · next fn a =>
          cases hf : toTm bp bs ds gs fn <;> cases ha : toTp bp bs ds a <;> simp_all
          cases h; simp [toTm_weaken_append_g bp fn bs ds gs gs' _ hf]
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp [toTm_weaken_append_g bp b (.tp :: bs) ds gs gs' b' hb']
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp [toTm_weaken_append_g bp b (.tp :: bs) ds gs gs' b' hb']
      · cases h
  | .code _, _, _, _, _, _, h | .str _, _, _, _, _, _, h | .name _, _, _, _, _, _, h
  | .var _, _, _, _, _, _, h | .loc _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_weaken_append_d (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds ds' gs : List Nat) (m : Tm),
      toTm bp bs ds gs t = some m → toTm bp bs (ds ++ ds') gs t = some m
  | .bvar _, _, _, _, _, _, h => by simpa [toTm] using h
  | .app f args, bs, ds, ds', gs, m, h => by
      unfold toTm at h ⊢
      split at h
      · exact h
      · exact h
      · exact h
      · next fn u =>
          cases hf : toTm bp bs ds gs fn <;> cases hu : toTm bp bs ds gs u <;> simp_all
          cases h; simp [toTm_weaken_append_d bp fn bs ds ds' gs _ hf, toTm_weaken_append_d bp u bs ds ds' gs _ hu]
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          cases h; simp [toTp_weaken_append bp a bs ds ds' _ ha, toTm_weaken_append_d bp b (.tm :: bs) ds ds' gs _ hb]
      · next p q =>
          cases hp : toTm bp bs ds gs p <;> cases hq : toTm bp bs ds gs q <;> simp_all
          cases h; simp [toTm_weaken_append_d bp p bs ds ds' gs _ hp, toTm_weaken_append_d bp q bs ds ds' gs _ hq]
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toTm bp (.tm :: bs) ds gs b <;> simp_all
          cases h; simp [toTp_weaken_append bp a bs ds ds' _ ha, toTm_weaken_append_d bp b (.tm :: bs) ds ds' gs _ hb]
      · next fn a =>
          cases hf : toTm bp bs ds gs fn <;> cases ha : toTp bp bs ds a <;> simp_all
          cases h; simp [toTm_weaken_append_d bp fn bs ds ds' gs _ hf, toTp_weaken_append bp a bs ds ds' _ ha]
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp [toTm_weaken_append_d bp b (.tp :: bs) ds ds' gs b' hb']
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp [toTm_weaken_append_d bp b (.tp :: bs) ds ds' gs b' hb']
      · cases h
  | .code _, _, _, _, _, _, h | .str _, _, _, _, _, _, h | .name _, _, _, _, _, _, h
  | .var _, _, _, _, _, _, h | .loc _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_cons_g_shift (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds gs : List Nat) (k : Nat),
      k ∉ namesOf t →
      toTm bp bs ds (k :: gs) t = (toTm bp bs ds gs t).map (tmShift (countKind .tm bs) 1)
  | .bvar i, bs, _, _, _, _ => by
      simp only [toTm]
      cases hl : lookupBVar .tm bs i with
      | none => rfl
      | some c =>
          have hlt := lookupBVar_lt hl
          simp [tmShift, UNat.toNat_ofNat, hlt]
  | .app f args, bs, ds, gs, k, hk => by
      unfold toTm
      split
      · next k' =>
          have hne : k' ≠ k := by
            intro heq; subst heq; exact hk (by simp [namesOf, namesOfList])
          rw [idxOf?_cons_ne hne]
          cases hi : idxOf? k' gs with
          | none => rfl
          | some p =>
              have hge : ¬ (countKind .tm bs + p < countKind .tm bs) := by omega
              simp only [Option.map_some, tmShift, UNat.toNat_ofNat, hge, ↓reduceIte,
                Option.some.injEq, Tm.db.injEq]
              exact congrArg UNat.ofNat (by omega)
      · next i => split <;> simp [tmShift]
      · next c => split <;> simp [tmShift]
      · next fn u =>
          have hk1 : k ∉ namesOf fn := fun h => hk (by simp [namesOf, namesOfList, h])
          have hk2 : k ∉ namesOf u := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp fn bs ds gs k hk1, toTm_cons_g_shift bp u bs ds gs k hk2]
          cases toTm bp bs ds gs fn <;> cases toTm bp bs ds gs u <;> simp [tmShift]
      · next a b =>
          have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp b (.tm :: bs) ds gs k hkb]
          have hc : countKind .tm (.tm :: bs) = countKind .tm bs + 1 := by simp [countKind]; omega
          rw [hc]
          cases toTp bp bs ds a <;> cases toTm bp (.tm :: bs) ds gs b <;> simp [tmShift]
      · next p q =>
          have hk1 : k ∉ namesOf p := fun h => hk (by simp [namesOf, namesOfList, h])
          have hk2 : k ∉ namesOf q := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp p bs ds gs k hk1, toTm_cons_g_shift bp q bs ds gs k hk2]
          cases toTm bp bs ds gs p <;> cases toTm bp bs ds gs q <;> simp [tmShift]
      · next a b =>
          have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp b (.tm :: bs) ds gs k hkb]
          have hc : countKind .tm (.tm :: bs) = countKind .tm bs + 1 := by simp [countKind]; omega
          rw [hc]
          cases toTp bp bs ds a <;> cases toTm bp (.tm :: bs) ds gs b <;> simp [tmShift]
      · next fn a =>
          have hkf : k ∉ namesOf fn := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp fn bs ds gs k hkf]
          cases toTm bp bs ds gs fn <;> cases toTp bp bs ds a <;> simp [tmShift]
      · next b =>
          have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp b (.tp :: bs) ds gs k hkb]
          have hc : countKind .tm (.tp :: bs) = countKind .tm bs := by simp [countKind]
          rw [hc]
          cases toTm bp (.tp :: bs) ds gs b <;> simp [tmShift]
      · next b =>
          have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
          rw [toTm_cons_g_shift bp b (.tp :: bs) ds gs k hkb]
          have hc : countKind .tm (.tp :: bs) = countKind .tm bs := by simp [countKind]
          rw [hc]
          cases toTm bp (.tp :: bs) ds gs b <;> simp [tmShift]
      · rfl
  | .code _, _, _, _, _, _ | .str _, _, _, _, _, _ | .name _, _, _, _, _, _
  | .var _, _, _, _, _, _ | .loc _, _, _, _, _, _ | .fresh _, _, _, _, _, _
  | .lam _, _, _, _, _, _ => by simp [toTm]
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTp_lift_bstack (bp : BasePolicy) :
    ∀ (t : TTerm) (pre suf : List BKind) (ds : List Nat) (a : Tp),
      locallyClosed pre.length t = true →
      toTp bp pre ds t = some a →
      toTp bp (pre ++ suf) ds t = some (tpShift (countKind .tp pre) (countKind .tp suf) a)
  | .bvar i, pre, suf, ds, a, hlc, h => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [toTp, lookupBVar_append_lt .tp pre suf hlc]
      simp only [toTp, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have hlt := lookupBVar_lt hc
      simp [hc, tpShift, UNat.toNat_ofNat, hlt]
  | .app f args, pre, suf, ds, a, hlc, h => by
      unfold toTp at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          have hge : ¬ (countKind .tp pre + p < countKind .tp pre) := by omega
          simp only [hp, Option.map_some, tpShift, UNat.toNat_ofNat, hge, ↓reduceIte,
            countKind_append, Option.some.injEq, Tp.var.injEq]
          exact congrArg UNat.ofNat (by omega)
      · cases h; rfl
      · split at h
        · next hok => cases h; simp [hok, tpShift]
        · cases h
      · next x y =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hx : toTp bp pre ds x <;> cases hy : toTp bp pre ds y <;> simp_all
          subst a
          rw [toTp_lift_bstack bp x pre suf ds _ hlc.1 hx,
              toTp_lift_bstack bp y pre suf ds _ hlc.2 hy]
          rfl
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have ih := toTp_lift_bstack bp b (.tp :: pre) suf ds b' hlc hb'
          simp only [List.cons_append, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tp pre = countKind .tp pre + 1 := by omega
          simp [tpShift, hc]
      · cases h
  | .code _, _, _, _, _, _, h | .str _, _, _, _, _, _, h | .name _, _, _, _, _, _, h
  | .var _, _, _, _, _, _, h | .loc _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, h => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem tpShift_zero_id (c : Nat) (a : Tp) : tpShift c 0 a = a := by
  induction a generalizing c with
  | var i =>
      simp only [tpShift]
      split
      · rfl
      · simp [UNat.ofNat_toNat]
  | prop | base _ => rfl
  | arr x y ihx ihy => simp [tpShift, ihx, ihy]
  | all b ih => simp [tpShift, ih]

theorem tmShift_zero_id (c : Nat) (m : Tm) : tmShift c 0 m = m := by
  induction m generalizing c with
  | db i =>
      simp only [tmShift]
      split
      · rfl
      · simp [UNat.ofNat_toNat]
  | named _ | prim _ => rfl
  | app f x ihf ihx => simp [tmShift, ihf, ihx]
  | lam _ b ih | all _ b ih => simp [tmShift, ih]
  | imp p q ihp ihq => simp [tmShift, ihp, ihq]
  | typeApp f _ ih | typeLam b ih | typeAll b ih => simp [tmShift, ih]

theorem toTm_lift_bstack_tmOnly (bp : BasePolicy) :
    ∀ (t : TTerm) (pre suf : List BKind) (ds gs : List Nat) (m : Tm),
      countKind .tp suf = 0 →
      locallyClosed pre.length t = true →
      toTm bp pre ds gs t = some m →
      toTm bp (pre ++ suf) ds gs t = some (tmShift (countKind .tm pre) (countKind .tm suf) m)
  | .bvar i, pre, suf, ds, gs, m, _, hlc, h => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [toTm, lookupBVar_append_lt .tm pre suf hlc]
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨c, hc, rfl⟩ := h
      have hlt := lookupBVar_lt hc
      simp [hc, tmShift, UNat.toNat_ofNat, hlt]
  | .app f args, pre, suf, ds, gs, m, htp0, hlc, h => by
      unfold toTm at h ⊢
      split at h
      · next k =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨p, hp, rfl⟩ := h
          have hge : ¬ (countKind .tm pre + p < countKind .tm pre) := by omega
          simp only [hp, Option.map_some, tmShift, UNat.toNat_ofNat, hge, ↓reduceIte,
            countKind_append, Option.some.injEq, Tm.db.injEq]
          exact congrArg UNat.ofNat (by omega)
      · split at h
        · next hok => cases h; simp [hok, tmShift]
        · cases h
      · split at h
        · next hok => cases h; simp [hok, tmShift]
        · cases h
      · next fn u =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp pre ds gs fn <;> cases hu : toTm bp pre ds gs u <;> simp_all
          subst m
          rw [toTm_lift_bstack_tmOnly bp fn pre suf ds gs _ htp0 hlc.1 hf,
              toTm_lift_bstack_tmOnly bp u pre suf ds gs _ htp0 hlc.2 hu]
          rfl
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp pre ds a <;> cases hb : toTm bp (.tm :: pre) ds gs b <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.1 ha
          rw [htp0, tpShift_zero_id] at hta
          have htb := toTm_lift_bstack_tmOnly bp b (.tm :: pre) suf ds gs _ htp0 hlc.2 hb
          have hc : countKind .tm (.tm :: pre) = countKind .tm pre + 1 := by simp [countKind]; omega
          simp only [List.cons_append, hc] at htb
          rw [hta, htb]; rfl
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp pre ds gs p <;> cases hq : toTm bp pre ds gs q <;> simp_all
          subst m
          rw [toTm_lift_bstack_tmOnly bp p pre suf ds gs _ htp0 hlc.1 hp,
              toTm_lift_bstack_tmOnly bp q pre suf ds gs _ htp0 hlc.2 hq]
          rfl
      · next a b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases ha : toTp bp pre ds a <;> cases hb : toTm bp (.tm :: pre) ds gs b <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.1 ha
          rw [htp0, tpShift_zero_id] at hta
          have htb := toTm_lift_bstack_tmOnly bp b (.tm :: pre) suf ds gs _ htp0 hlc.2 hb
          have hc : countKind .tm (.tm :: pre) = countKind .tm pre + 1 := by simp [countKind]; omega
          simp only [List.cons_append, hc] at htb
          rw [hta, htb]; rfl
      · next fn a =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp pre ds gs fn <;> cases ha : toTp bp pre ds a <;> simp_all
          subst m
          have hta := toTp_lift_bstack bp a pre suf ds _ hlc.2 ha
          rw [htp0, tpShift_zero_id] at hta
          rw [toTm_lift_bstack_tmOnly bp fn pre suf ds gs _ htp0 hlc.1 hf, hta]; rfl
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have htb := toTm_lift_bstack_tmOnly bp b (.tp :: pre) suf ds gs b' htp0 hlc hb'
          have hc : countKind .tm (.tp :: pre) = countKind .tm pre := by simp [countKind]
          simp only [List.cons_append, hc] at htb
          rw [htb]; rfl
      · next b =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          have htb := toTm_lift_bstack_tmOnly bp b (.tp :: pre) suf ds gs b' htp0 hlc hb'
          have hc : countKind .tm (.tp :: pre) = countKind .tm pre := by simp [countKind]
          simp only [List.cons_append, hc] at htb
          rw [htb]; rfl
      · cases h
  | .code _, _, _, _, _, _, _, _, h | .str _, _, _, _, _, _, _, _, h
  | .name _, _, _, _, _, _, _, _, h | .var _, _, _, _, _, _, _, _, h
  | .loc _, _, _, _, _, _, _, _, h | .fresh _, _, _, _, _, _, _, _, h
  | .lam _, _, _, _, _, _, _, _, h => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-! ## Exact variable opening lemmas (`freshAtom k` ↔ bound `.bvar`) -/

private theorem hoSubst_fresh_not_lv (k d : Nat) (x : TTerm) (n : Nat)
    (h : hoSubst (hoInstMap d (freshAtom k)) x = .app "lv" [.name n]) :
    x = .app "lv" [.name n] := by
  cases x with
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      split at h
      · cases h
      · split at h
        · simp [freshAtom] at h
        · cases h
  | app f args =>
      simp only [hoSubst, TCalcSpec.Term.app.injEq] at h
      rcases h with ⟨rfl, hargs⟩
      cases args with
      | nil => simp [hoSubstList] at hargs
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [hoSubstList] at hargs
          | nil =>
              simp only [hoSubstList, List.cons.injEq, and_true] at hargs
              cases a with
              | bvar i =>
                  simp only [hoSubst, hoInstMap] at hargs
                  split at hargs
                  · cases hargs
                  · split at hargs
                    · simp [freshAtom] at hargs
                    · cases hargs
              | name m =>
                  simp only [hoSubst, TCalcSpec.Term.name.injEq] at hargs; rw [hargs]
              | app _ _ | code _ | str _ | var _ | loc _ | fresh _ | lam _ =>
                  simp [hoSubst] at hargs
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | lam _ =>
      simp [hoSubst] at h

private theorem hoSubst_fresh_not_lam (k d : Nat) (x b' : TTerm)
    (h : hoSubst (hoInstMap d (freshAtom k)) x = .lam b') :
    ∃ b, x = .lam b ∧ b' = hoSubst (hoInstMap (d + 1) (freshAtom k)) b := by
  cases x with
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      split at h
      · cases h
      · split at h
        · simp [freshAtom] at h
        · cases h
  | lam b =>
      rw [hoSubst_lam_hoInstMap (locallyClosed_freshAtom k)] at h
      injection h with hb
      exact ⟨b, rfl, hb.symm⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ =>
      simp [hoSubst] at h

private theorem hoSubst_fresh_eq_bvar (k d : Nat) (x : TTerm) (j : Nat)
    (h : hoSubst (hoInstMap d (freshAtom k)) x = .bvar j) :
    (x = .bvar j ∧ j < d) ∨ (x = .bvar (j + 1) ∧ d ≤ j) := by
  cases x with
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      by_cases h1 : i < d
      · simp only [h1, ↓reduceIte, TCalcSpec.Term.bvar.injEq] at h; subst h; exact Or.inl ⟨rfl, h1⟩
      · by_cases h2 : i = d
        · simp [h2, freshAtom] at h
        · simp only [h1, h2, ↓reduceIte, TCalcSpec.Term.bvar.injEq] at h
          exact Or.inr ⟨by congr 1; omega, by omega⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | lam _ =>
      simp [hoSubst] at h

private theorem hoSubst_fresh_eq_fresh (k d : Nat) (x : TTerm) (m : Nat)
    (h : hoSubst (hoInstMap d (freshAtom k)) x = freshAtom m) :
    (x = .bvar d ∧ m = k) ∨ x = freshAtom m := by
  cases x with
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      by_cases h1 : i < d
      · simp [h1, freshAtom] at h
      · by_cases h2 : i = d
        · subst h2
          simp only [h1, ↓reduceIte, freshAtom, TCalcSpec.Term.app.injEq, List.cons.injEq,
            TCalcSpec.Term.name.injEq, true_and, and_true] at h
          exact Or.inl ⟨rfl, h.symm⟩
        · simp [h1, h2, freshAtom] at h
  | app f args =>
      simp only [hoSubst, freshAtom, TCalcSpec.Term.app.injEq] at h
      rcases h with ⟨rfl, hargs⟩
      cases args with
      | nil => simp [hoSubstList] at hargs
      | cons a rest =>
          cases rest with
          | cons _ _ => simp [hoSubstList] at hargs
          | nil =>
              simp only [hoSubstList, List.cons.injEq, and_true] at hargs
              have := hoSubst_fresh_not_lv k d a m hargs
              exact Or.inr (by simp [freshAtom, this])
  | code _ | str _ | name _ | var _ | loc _ | fresh _ | lam _ =>
      simp [hoSubst, freshAtom] at h

private theorem tp_open_app_none (bp : BasePolicy) (bs : List BKind) (ds : List Nat)
    (f : String) (args : List TTerm)
    (h1 : f ≠ "fv") (h2 : f ≠ "Prop") (h3 : f ≠ "Base") (h4 : f ≠ "Arr") (h5 : f ≠ "Forall") :
    toTp bp bs ds (.app f args) = none := by
  unfold toTp
  split <;> simp_all

private theorem tm_open_app_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat)
    (f : String) (args : List TTerm)
    (h1 : f ≠ "fv") (h2 : f ≠ "Prim") (h3 : f ≠ "Named") (h4 : f ≠ "App") (h5 : f ≠ "Lam")
    (h6 : f ≠ "Imp") (h7 : f ≠ "All") (h8 : f ≠ "TypeApp") (h9 : f ≠ "TypeLam")
    (h10 : f ≠ "TypeAll") :
    toTm bp bs ds gs (.app f args) = none := by
  unfold toTm
  split <;> simp_all

private theorem pf_open_app_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat)
    (f : String) (args : List TTerm)
    (h1 : f ≠ "Hyp") (h2 : f ≠ "Known") (h3 : f ≠ "TermApp") (h4 : f ≠ "ProofApp")
    (h5 : f ≠ "ProofLam") (h6 : f ≠ "TermLam") (h7 : f ≠ "PfTypeApp") (h8 : f ≠ "PfTypeLam") :
    toPf bp bs ds gs hs (.app f args) = none := by
  unfold toPf
  split <;> simp_all


private theorem toTp_fv_none (bp : BasePolicy) (bs : List BKind) (ds : List Nat) (x : TTerm)
    (h : ∀ m, x ≠ .app "lv" [.name m]) : toTp bp bs ds (.app "fv" [x]) = none := by
  unfold toTp; split <;> first | rfl | simp_all

private theorem toTp_forall_none (bp : BasePolicy) (bs : List BKind) (ds : List Nat) (x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toTp bp bs ds (.app "Forall" [x]) = none := by
  unfold toTp; split <;> first | rfl | simp_all

private theorem toTm_fv_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (x : TTerm)
    (h : ∀ m, x ≠ .app "lv" [.name m]) : toTm bp bs ds gs (.app "fv" [x]) = none := by
  unfold toTm; split <;> first | rfl | simp_all

private theorem toTm_lam_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (a x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toTm bp bs ds gs (.app "Lam" [a, x]) = none := by
  unfold toTm; split <;> first | rfl | simp_all

private theorem toTm_all_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (a x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toTm bp bs ds gs (.app "All" [a, x]) = none := by
  unfold toTm; split <;> first | rfl | simp_all

private theorem toTm_tlam_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toTm bp bs ds gs (.app "TypeLam" [x]) = none := by
  unfold toTm; split <;> first | rfl | simp_all

private theorem toTm_tall_none (bp : BasePolicy) (bs : List BKind) (ds gs : List Nat) (x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toTm bp bs ds gs (.app "TypeAll" [x]) = none := by
  unfold toTm; split <;> first | rfl | simp_all

private theorem toPf_hyp_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (x : TTerm)
    (hb : ∀ j, x ≠ .bvar j) (hf : ∀ m, x ≠ freshAtom m) :
    toPf bp bs ds gs hs (.app "Hyp" [x]) = none := by
  unfold toPf; split <;> first | rfl | simp_all [freshAtom]

private theorem toPf_plam_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (p x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toPf bp bs ds gs hs (.app "ProofLam" [p, x]) = none := by
  unfold toPf; split <;> first | rfl | simp_all

private theorem toPf_mlam_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (a x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toPf bp bs ds gs hs (.app "TermLam" [a, x]) = none := by
  unfold toPf; split <;> first | rfl | simp_all

private theorem toPf_tlam_none (bp : BasePolicy) (bs : List BKind) (ds gs hs : List Nat) (x : TTerm)
    (h : ∀ b, x ≠ .lam b) : toPf bp bs ds gs hs (.app "PfTypeLam" [x]) = none := by
  unfold toPf; split <;> first | rfl | simp_all

theorem idxOf?_eq_none_of_not_mem {x : Nat} {xs : List Nat} (h : x ∉ xs) :
    idxOf? x xs = none := by
  cases hi : idxOf? x xs with
  | none => rfl
  | some p => exact absurd (idxOf?_mem hi) h

/-- General binder opening for `toTp` for any binder kind `k0 : BKind`. -/
theorem toTp_open (bp : BasePolicy) :
    ∀ (t : TTerm) (k0 : BKind) (pre : List BKind) (ds : List Nat) (k : Nat),
      locallyClosed (pre.length + 1) t = true →
      k ∉ namesOf t →
      k ∉ ds →
      toTp bp pre (if k0 == .tp then k :: ds else ds)
          (hoSubst (hoInstMap pre.length (freshAtom k)) t) =
        toTp bp (pre ++ [k0]) ds t
  | .bvar i, k0, pre, ds, k, hlc, _, hkds => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp [h1, toTp, lookupBVar_append_lt .tp pre [k0] h1]
      · have h2 : i = pre.length := by omega
        subst h2
        cases k0 with
        | tp => simp [toTp, freshAtom, idxOf?_cons_eq, lookupBVar_append_eq]
        | tm => simp [toTp, freshAtom, idxOf?_eq_none_of_not_mem hkds, lookupBVar_append_eq]
        | pf => simp [toTp, freshAtom, idxOf?_eq_none_of_not_mem hkds, lookupBVar_append_eq]
  | .app f args, k0, pre, ds, k, hlc, hk, hkds => by
      simp only [hoSubst]
      by_cases hf1 : f = "fv"
      · subst hf1
        cases args with
        | cons x rest =>
            cases rest with
            | nil =>
                simp only [hoSubstList]
                by_cases hlv : ∃ m, hoSubst (hoInstMap pre.length (freshAtom k)) x = .app "lv" [.name m]
                · obtain ⟨m, hx⟩ := hlv
                  rw [hx]
                  have hxe := hoSubst_fresh_not_lv k pre.length x m hx
                  subst hxe
                  have hne : m ≠ k := by
                    intro heq; subst heq; exact hk (by simp [namesOf, namesOfList])
                  cases k0 <;> simp [toTp, idxOf?_cons_ne hne, countKind_append, countKind]
                  congr 1; funext p; simp only [Function.comp_apply, Tp.var.injEq]
                  exact congrArg UNat.ofNat (by omega)
                · have hnot1 : ∀ m, hoSubst (hoInstMap pre.length (freshAtom k)) x ≠ .app "lv" [.name m] :=
                    fun m hm => hlv ⟨m, hm⟩
                  have hnot2 : ∀ m, x ≠ .app "lv" [.name m] :=
                    fun m hm => hlv ⟨m, by rw [hm]; rfl⟩
                  rw [toTp_fv_none _ _ _ _ hnot1, toTp_fv_none _ _ _ _ hnot2]
            | cons _ _ => simp [hoSubstList, toTp]
        | nil => simp [hoSubstList, toTp]
      · by_cases hf2 : f = "Prop"
        · subst hf2; cases args <;> simp [hoSubstList, toTp]
        · by_cases hf3 : f = "Base"
          · subst hf3
            cases args with
            | nil => simp [hoSubstList, toTp]
            | cons i rest =>
                cases rest with
                | nil =>
                    simp only [hoSubstList, toTp, BasePolicy.baseOk_subst_fresh]
                    cases hok : bp.baseOk i with
                    | false => simp
                    | true =>
                        have ⟨_, hidx⟩ := bp.baseIdx_subst_of_ok (S := hoInstMap pre.length (freshAtom k)) hok
                        simp [hidx]
                | cons _ _ => simp [hoSubstList, toTp]
          · by_cases hf4 : f = "Arr"
            · subst hf4
              cases args with
              | cons x rest =>
                  cases rest with
                  | cons y rest2 =>
                      cases rest2 with
                      | nil =>
                          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                          have hkx : k ∉ namesOf x := fun h => hk (by simp [namesOf, namesOfList, h])
                          have hky : k ∉ namesOf y := fun h => hk (by simp [namesOf, namesOfList, h])
                          simp only [hoSubstList, toTp]
                          rw [toTp_open bp x k0 pre ds k hlc.1 hkx hkds,
                              toTp_open bp y k0 pre ds k hlc.2 hky hkds]
                      | cons _ _ => simp [hoSubstList, toTp]
                  | nil => simp [hoSubstList, toTp]
              | nil => simp [hoSubstList, toTp]
            · by_cases hf5 : f = "Forall"
              · subst hf5
                cases args with
                | cons x rest =>
                    cases rest with
                    | nil =>
                        simp only [hoSubstList]
                        cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                        | lam b' =>
                            obtain ⟨b, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x b' hx
                            simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                            have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
                            simp only [toTp]
                            have ih := toTp_open bp b k0 (.tp :: pre) ds k hlc hkb hkds
                            simpa [List.cons_append, List.length_cons] using congrArg (Option.map Tp.all) ih
                        | _ =>
                            have hnot : ∀ b, x ≠ .lam b := by
                              intro b heq; subst heq; simp [hoSubst] at hx
                            rw [toTp_forall_none _ _ _ _ hnot]; simp [toTp]
                    | cons _ _ => simp [hoSubstList, toTp]
                | nil => simp [hoSubstList, toTp]
              · rw [tp_open_app_none _ _ _ f _ hf1 hf2 hf3 hf4 hf5,
                    tp_open_app_none _ _ _ f _ hf1 hf2 hf3 hf4 hf5]
  | .code _, _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _, _ | .name _, _, _, _, _, _, _, _
  | .var _, _, _, _, _, _, _, _ | .loc _, _, _, _, _, _, _, _ | .fresh _, _, _, _, _, _, _, _
  | .lam _, _, _, _, _, _, _, _ => by simp [hoSubst, toTp]
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- General binder opening for `toTm` for any binder kind `k0 : BKind`. -/
theorem toTm_open (bp : BasePolicy) :
    ∀ (t : TTerm) (k0 : BKind) (pre : List BKind) (ds gs : List Nat) (k : Nat),
      locallyClosed (pre.length + 1) t = true →
      k ∉ namesOf t →
      k ∉ ds →
      k ∉ gs →
      toTm bp pre (if k0 == .tp then k :: ds else ds) (if k0 == .tm then k :: gs else gs)
          (hoSubst (hoInstMap pre.length (freshAtom k)) t) =
        toTm bp (pre ++ [k0]) ds gs t
  | .bvar i, k0, pre, ds, gs, k, hlc, _, _, hkgs => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp [h1, toTm, lookupBVar_append_lt .tm pre [k0] h1]
      · have h2 : i = pre.length := by omega
        subst h2
        cases k0 with
        | tp => simp [toTm, freshAtom, idxOf?_eq_none_of_not_mem hkgs, lookupBVar_append_eq]
        | tm => simp [toTm, freshAtom, idxOf?_cons_eq, lookupBVar_append_eq]
        | pf => simp [toTm, freshAtom, idxOf?_eq_none_of_not_mem hkgs, lookupBVar_append_eq]
  | .app f args, k0, pre, ds, gs, k, hlc, hk, hkds, hkgs => by
      simp only [hoSubst]
      by_cases hf1 : f = "fv"
      · subst hf1
        cases args with
        | cons x rest =>
            cases rest with
            | nil =>
                simp only [hoSubstList]
                by_cases hlv : ∃ m, hoSubst (hoInstMap pre.length (freshAtom k)) x = .app "lv" [.name m]
                · obtain ⟨m, hx⟩ := hlv
                  rw [hx]
                  have hxe := hoSubst_fresh_not_lv k pre.length x m hx
                  subst hxe
                  have hne : m ≠ k := by
                    intro heq; subst heq; exact hk (by simp [namesOf, namesOfList])
                  cases k0 <;> simp [toTm, idxOf?_cons_ne hne, countKind_append, countKind]
                  congr 1; funext p; simp only [Function.comp_apply, Tm.db.injEq]
                  exact congrArg UNat.ofNat (by omega)
                · have hnot1 : ∀ m, hoSubst (hoInstMap pre.length (freshAtom k)) x ≠ .app "lv" [.name m] :=
                    fun m hm => hlv ⟨m, hm⟩
                  have hnot2 : ∀ m, x ≠ .app "lv" [.name m] :=
                    fun m hm => hlv ⟨m, by rw [hm]; rfl⟩
                  rw [toTm_fv_none _ _ _ _ _ hnot1, toTm_fv_none _ _ _ _ _ hnot2]
            | cons _ _ => simp [hoSubstList, toTm]
        | nil => simp [hoSubstList, toTm]
      · by_cases hf2 : f = "Prim"
        · subst hf2
          cases args with
          | cons i rest =>
              cases rest with
              | nil =>
                  simp only [hoSubstList, toTm, isGroundIdx_subst_fresh_iff]
                  cases hg : isGroundIdx i with
                  | false => simp
                  | true =>
                      have hlc0 : locallyClosed 0 i = true := by
                        simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
                      simp [hoSubst_closed0 hlc0]
              | cons _ _ => simp [hoSubstList, toTm]
          | nil => simp [hoSubstList, toTm]
        · by_cases hf3 : f = "Named"
          · subst hf3
            cases args with
            | cons c rest =>
                cases rest with
                | nil =>
                    simp only [hoSubstList, toTm, isGroundIdx_subst_fresh_iff]
                    cases hg : isGroundIdx c with
                    | false => simp
                    | true =>
                        have hlc0 : locallyClosed 0 c = true := by
                          simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
                        simp [hoSubst_closed0 hlc0]
                | cons _ _ => simp [hoSubstList, toTm]
            | nil => simp [hoSubstList, toTm]
          · by_cases hf4 : f = "App"
            · subst hf4
              cases args with
              | cons fn rest =>
                  cases rest with
                  | cons u rest2 =>
                      cases rest2 with
                      | nil =>
                          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                          have hk1 : k ∉ namesOf fn := fun h => hk (by simp [namesOf, namesOfList, h])
                          have hk2 : k ∉ namesOf u := fun h => hk (by simp [namesOf, namesOfList, h])
                          simp only [hoSubstList, toTm]
                          rw [toTm_open bp fn k0 pre ds gs k hlc.1 hk1 hkds hkgs,
                              toTm_open bp u k0 pre ds gs k hlc.2 hk2 hkds hkgs]
                      | cons _ _ => simp [hoSubstList, toTm]
                  | nil => simp [hoSubstList, toTm]
              | nil => simp [hoSubstList, toTm]
            · by_cases hf5 : f = "Lam"
              · subst hf5
                cases args with
                | cons a rest =>
                    cases rest with
                    | cons x rest2 =>
                        cases rest2 with
                        | nil =>
                            simp only [hoSubstList]
                            cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                            | lam b' =>
                                obtain ⟨b, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x b' hx
                                simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                have hka : k ∉ namesOf a := fun h => hk (by simp [namesOf, namesOfList, h])
                                have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
                                simp only [toTm]
                                rw [toTp_open bp a k0 pre ds k hlc.1 hka hkds]
                                have ih := toTm_open bp b k0 (.tm :: pre) ds gs k hlc.2 hkb hkds hkgs
                                simp only [List.cons_append, List.length_cons] at ih; rw [ih]
                            | _ =>
                                have hnot : ∀ b, x ≠ .lam b := by
                                  intro b heq; subst heq; simp [hoSubst] at hx
                                rw [toTm_lam_none _ _ _ _ _ _ hnot]; simp [toTm]
                        | cons _ _ => simp [hoSubstList, toTm]
                    | nil => simp [hoSubstList, toTm]
                | nil => simp [hoSubstList, toTm]
              · by_cases hf6 : f = "Imp"
                · subst hf6
                  cases args with
                  | cons p rest =>
                      cases rest with
                      | cons q rest2 =>
                          cases rest2 with
                          | nil =>
                              simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                              have hk1 : k ∉ namesOf p := fun h => hk (by simp [namesOf, namesOfList, h])
                              have hk2 : k ∉ namesOf q := fun h => hk (by simp [namesOf, namesOfList, h])
                              simp only [hoSubstList, toTm]
                              rw [toTm_open bp p k0 pre ds gs k hlc.1 hk1 hkds hkgs,
                                  toTm_open bp q k0 pre ds gs k hlc.2 hk2 hkds hkgs]
                          | cons _ _ => simp [hoSubstList, toTm]
                      | nil => simp [hoSubstList, toTm]
                  | nil => simp [hoSubstList, toTm]
                · by_cases hf7 : f = "All"
                  · subst hf7
                    cases args with
                    | cons a rest =>
                        cases rest with
                        | cons x rest2 =>
                            cases rest2 with
                            | nil =>
                                simp only [hoSubstList]
                                cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                                | lam b' =>
                                    obtain ⟨b, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x b' hx
                                    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                    have hka : k ∉ namesOf a := fun h => hk (by simp [namesOf, namesOfList, h])
                                    have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
                                    simp only [toTm]
                                    rw [toTp_open bp a k0 pre ds k hlc.1 hka hkds]
                                    have ih := toTm_open bp b k0 (.tm :: pre) ds gs k hlc.2 hkb hkds hkgs
                                    simp only [List.cons_append, List.length_cons] at ih; rw [ih]
                                | _ =>
                                    have hnot : ∀ b, x ≠ .lam b := by
                                      intro b heq; subst heq; simp [hoSubst] at hx
                                    rw [toTm_all_none _ _ _ _ _ _ hnot]; simp [toTm]
                            | cons _ _ => simp [hoSubstList, toTm]
                        | nil => simp [hoSubstList, toTm]
                    | nil => simp [hoSubstList, toTm]
                  · by_cases hf8 : f = "TypeApp"
                    · subst hf8
                      cases args with
                      | cons fn rest =>
                          cases rest with
                          | cons a rest2 =>
                              cases rest2 with
                              | nil =>
                                  simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                  have hk1 : k ∉ namesOf fn := fun h => hk (by simp [namesOf, namesOfList, h])
                                  have hk2 : k ∉ namesOf a := fun h => hk (by simp [namesOf, namesOfList, h])
                                  simp only [hoSubstList, toTm]
                                  rw [toTm_open bp fn k0 pre ds gs k hlc.1 hk1 hkds hkgs,
                                      toTp_open bp a k0 pre ds k hlc.2 hk2 hkds]
                              | cons _ _ => simp [hoSubstList, toTm]
                          | nil => simp [hoSubstList, toTm]
                      | nil => simp [hoSubstList, toTm]
                    · by_cases hf9 : f = "TypeLam"
                      · subst hf9
                        cases args with
                        | cons x rest =>
                            cases rest with
                            | nil =>
                                simp only [hoSubstList]
                                cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                                | lam b' =>
                                    obtain ⟨b, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x b' hx
                                    simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                    have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
                                    simp only [toTm]
                                    have ih := toTm_open bp b k0 (.tp :: pre) ds gs k hlc hkb hkds hkgs
                                    simpa [List.cons_append, List.length_cons] using congrArg (Option.map Tm.typeLam) ih
                                | _ =>
                                    have hnot : ∀ b, x ≠ .lam b := by
                                      intro b heq; subst heq; simp [hoSubst] at hx
                                    rw [toTm_tlam_none _ _ _ _ _ hnot]; simp [toTm]
                            | cons _ _ => simp [hoSubstList, toTm]
                        | nil => simp [hoSubstList, toTm]
                      · by_cases hf10 : f = "TypeAll"
                        · subst hf10
                          cases args with
                          | cons x rest =>
                              cases rest with
                              | nil =>
                                  simp only [hoSubstList]
                                  cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                                  | lam b' =>
                                      obtain ⟨b, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x b' hx
                                      simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                      have hkb : k ∉ namesOf b := fun h => hk (by simp [namesOf, namesOfList, h])
                                      simp only [toTm]
                                      have ih := toTm_open bp b k0 (.tp :: pre) ds gs k hlc hkb hkds hkgs
                                      simpa [List.cons_append, List.length_cons] using congrArg (Option.map Tm.typeAll) ih
                                  | _ =>
                                      have hnot : ∀ b, x ≠ .lam b := by
                                        intro b heq; subst heq; simp [hoSubst] at hx
                                      rw [toTm_tall_none _ _ _ _ _ hnot]; simp [toTm]
                              | cons _ _ => simp [hoSubstList, toTm]
                          | nil => simp [hoSubstList, toTm]
                        · rw [tm_open_app_none _ _ _ _ f _ hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10,
                              tm_open_app_none _ _ _ _ f _ hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8 hf9 hf10]
  | .code _, _, _, _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _, _, _, _
  | .name _, _, _, _, _, _, _, _, _, _ | .var _, _, _, _, _, _, _, _, _, _
  | .loc _, _, _, _, _, _, _, _, _, _ | .fresh _, _, _, _, _, _, _, _, _, _
  | .lam _, _, _, _, _, _, _, _, _, _ => by simp [hoSubst, toTm]
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- General binder opening for `toPf` for any binder kind `k0 : BKind`. -/
theorem toPf_open (bp : BasePolicy) :
    ∀ (t : TTerm) (k0 : BKind) (pre : List BKind) (ds gs hs : List Nat) (k : Nat),
      locallyClosed (pre.length + 1) t = true →
      k ∉ namesOf t →
      k ∉ ds →
      k ∉ gs →
      k ∉ hs →
      toPf bp pre
          (if k0 == .tp then k :: ds else ds)
          (if k0 == .tm then k :: gs else gs)
          (if k0 == .pf then k :: hs else hs)
          (hoSubst (hoInstMap pre.length (freshAtom k)) t) =
        toPf bp (pre ++ [k0]) ds gs hs t
  | .bvar i, _, pre, _, _, _, k, _, _, _, _, _ => by
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp [h1, toPf]
      · by_cases h2 : i = pre.length <;> simp [h1, h2, freshAtom, toPf]
  | .app f args, k0, pre, ds, gs, hs, k, hlc, hk, hkds, hkgs, hkhs => by
      simp only [hoSubst]
      by_cases hf1 : f = "Hyp"
      · subst hf1
        cases args with
        | cons x rest =>
            cases rest with
            | nil =>
                simp only [hoSubstList]
                by_cases hbv : ∃ j, hoSubst (hoInstMap pre.length (freshAtom k)) x = .bvar j
                · obtain ⟨j, hx⟩ := hbv
                  rw [hx]
                  simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                  rcases hoSubst_fresh_eq_bvar k pre.length x j hx with ⟨rfl, hlt⟩ | ⟨rfl, hge⟩
                  · simp [toPf, lookupBVar_append_lt .pf pre [k0] hlt]
                  · simp only [locallyClosed, decide_eq_true_eq] at hlc; omega
                · by_cases hfr : ∃ m, hoSubst (hoInstMap pre.length (freshAtom k)) x = freshAtom m
                  · obtain ⟨m, hx⟩ := hfr
                    rw [hx]
                    rcases hoSubst_fresh_eq_fresh k pre.length x m hx with ⟨rfl, rfl⟩ | hxm
                    · cases k0 with
                      | tp => simp [toPf, freshAtom, idxOf?_eq_none_of_not_mem hkhs, lookupBVar_append_eq]
                      | tm => simp [toPf, freshAtom, idxOf?_eq_none_of_not_mem hkhs, lookupBVar_append_eq]
                      | pf => simp [toPf, freshAtom, idxOf?_cons_eq, lookupBVar_append_eq]
                    · rw [hxm] at hk ⊢
                      have hne : m ≠ k := by
                        intro heq; subst heq; exact hk (by simp [freshAtom, namesOf, namesOfList])
                      cases k0 <;> simp [toPf, freshAtom, idxOf?_cons_ne hne, countKind_append, countKind]
                      congr 1; funext p; simp only [Function.comp_apply, Pf.hyp.injEq]
                      exact congrArg UNat.ofNat (by omega)
                  · have hnb1 : ∀ j, hoSubst (hoInstMap pre.length (freshAtom k)) x ≠ .bvar j :=
                      fun j hj => hbv ⟨j, hj⟩
                    have hnf1 : ∀ m, hoSubst (hoInstMap pre.length (freshAtom k)) x ≠ freshAtom m :=
                      fun m hm => hfr ⟨m, hm⟩
                    have hnb2 : ∀ j, x ≠ .bvar j := by
                      intro j hj
                      rw [hj] at hnb1 hnf1
                      simp only [hoSubst, hoInstMap] at hnb1 hnf1
                      by_cases h1 : j < pre.length
                      · exact hnb1 j (by simp [h1])
                      · by_cases h2 : j = pre.length
                        · exact hnf1 k (by simp [h2])
                        · exact hnb1 (j - 1) (by simp [h1, h2])
                    have hnf2 : ∀ m, x ≠ freshAtom m :=
                      fun m hm => hnf1 m (by rw [hm]; rfl)
                    rw [toPf_hyp_none _ _ _ _ _ _ hnb1 hnf1, toPf_hyp_none _ _ _ _ _ _ hnb2 hnf2]
            | cons _ _ => simp [hoSubstList, toPf]
        | nil => simp [hoSubstList, toPf]
      · by_cases hf2 : f = "Known"
        · subst hf2
          cases args with
          | cons c rest =>
              cases rest with
              | nil =>
                  simp only [hoSubstList, toPf, isGroundIdx_subst_fresh_iff]
                  cases hg : isGroundIdx c with
                  | false => simp
                  | true =>
                      have hlc0 : locallyClosed 0 c = true := by
                        simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
                      simp [hoSubst_closed0 hlc0]
              | cons _ _ => simp [hoSubstList, toPf]
          | nil => simp [hoSubstList, toPf]
        · by_cases hf3 : f = "TermApp"
          · subst hf3
            cases args with
            | cons d rest =>
                cases rest with
                | cons u rest2 =>
                    cases rest2 with
                    | nil =>
                        simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                        have hk1 : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                        have hk2 : k ∉ namesOf u := fun h => hk (by simp [namesOf, namesOfList, h])
                        simp only [hoSubstList, toPf]
                        rw [toPf_open bp d k0 pre ds gs hs k hlc.1 hk1 hkds hkgs hkhs,
                            toTm_open bp u k0 pre ds gs k hlc.2 hk2 hkds hkgs]
                    | cons _ _ => simp [hoSubstList, toPf]
                | nil => simp [hoSubstList, toPf]
            | nil => simp [hoSubstList, toPf]
          · by_cases hf4 : f = "ProofApp"
            · subst hf4
              cases args with
              | cons d rest =>
                  cases rest with
                  | cons e rest2 =>
                      cases rest2 with
                      | nil =>
                          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                          have hk1 : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                          have hk2 : k ∉ namesOf e := fun h => hk (by simp [namesOf, namesOfList, h])
                          simp only [hoSubstList, toPf]
                          rw [toPf_open bp d k0 pre ds gs hs k hlc.1 hk1 hkds hkgs hkhs,
                              toPf_open bp e k0 pre ds gs hs k hlc.2 hk2 hkds hkgs hkhs]
                      | cons _ _ => simp [hoSubstList, toPf]
                  | nil => simp [hoSubstList, toPf]
              | nil => simp [hoSubstList, toPf]
            · by_cases hf5 : f = "ProofLam"
              · subst hf5
                cases args with
                | cons p rest =>
                    cases rest with
                    | cons x rest2 =>
                        cases rest2 with
                        | nil =>
                            simp only [hoSubstList]
                            cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                            | lam d' =>
                                obtain ⟨d, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x d' hx
                                simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                have hkp : k ∉ namesOf p := fun h => hk (by simp [namesOf, namesOfList, h])
                                have hkd : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                                simp only [toPf]
                                rw [toTm_open bp p k0 pre ds gs k hlc.1 hkp hkds hkgs]
                                have ih := toPf_open bp d k0 (.pf :: pre) ds gs hs k hlc.2 hkd hkds hkgs hkhs
                                simp only [List.cons_append, List.length_cons] at ih; rw [ih]
                            | _ =>
                                have hnot : ∀ d, x ≠ .lam d := by
                                  intro d heq; subst heq; simp [hoSubst] at hx
                                rw [toPf_plam_none _ _ _ _ _ _ _ hnot]; simp [toPf]
                        | cons _ _ => simp [hoSubstList, toPf]
                    | nil => simp [hoSubstList, toPf]
                | nil => simp [hoSubstList, toPf]
              · by_cases hf6 : f = "TermLam"
                · subst hf6
                  cases args with
                  | cons a rest =>
                      cases rest with
                      | cons x rest2 =>
                          cases rest2 with
                          | nil =>
                              simp only [hoSubstList]
                              cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                              | lam d' =>
                                  obtain ⟨d, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x d' hx
                                  simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                  have hka : k ∉ namesOf a := fun h => hk (by simp [namesOf, namesOfList, h])
                                  have hkd : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                                  simp only [toPf]
                                  rw [toTp_open bp a k0 pre ds k hlc.1 hka hkds]
                                  have ih := toPf_open bp d k0 (.tm :: pre) ds gs hs k hlc.2 hkd hkds hkgs hkhs
                                  simp only [List.cons_append, List.length_cons] at ih; rw [ih]
                              | _ =>
                                  have hnot : ∀ d, x ≠ .lam d := by
                                    intro d heq; subst heq; simp [hoSubst] at hx
                                  rw [toPf_mlam_none _ _ _ _ _ _ _ hnot]; simp [toPf]
                          | cons _ _ => simp [hoSubstList, toPf]
                      | nil => simp [hoSubstList, toPf]
                  | nil => simp [hoSubstList, toPf]
                · by_cases hf7 : f = "PfTypeApp"
                  · subst hf7
                    cases args with
                    | cons d rest =>
                        cases rest with
                        | cons a rest2 =>
                            cases rest2 with
                            | nil =>
                                simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                have hk1 : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                                have hk2 : k ∉ namesOf a := fun h => hk (by simp [namesOf, namesOfList, h])
                                simp only [hoSubstList, toPf]
                                rw [toPf_open bp d k0 pre ds gs hs k hlc.1 hk1 hkds hkgs hkhs,
                                    toTp_open bp a k0 pre ds k hlc.2 hk2 hkds]
                            | cons _ _ => simp [hoSubstList, toPf]
                        | nil => simp [hoSubstList, toPf]
                    | nil => simp [hoSubstList, toPf]
                  · by_cases hf8 : f = "PfTypeLam"
                    · subst hf8
                      cases args with
                      | cons x rest =>
                          cases rest with
                          | nil =>
                              simp only [hoSubstList]
                              cases hx : hoSubst (hoInstMap pre.length (freshAtom k)) x with
                              | lam d' =>
                                  obtain ⟨d, rfl, rfl⟩ := hoSubst_fresh_not_lam k pre.length x d' hx
                                  simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                                  have hkd : k ∉ namesOf d := fun h => hk (by simp [namesOf, namesOfList, h])
                                  simp only [toPf]
                                  have ih := toPf_open bp d k0 (.tp :: pre) ds gs hs k hlc hkd hkds hkgs hkhs
                                  simpa [List.cons_append, List.length_cons] using congrArg (Option.map Pf.typeLam) ih
                              | _ =>
                                  have hnot : ∀ d, x ≠ .lam d := by
                                    intro d heq; subst heq; simp [hoSubst] at hx
                                  rw [toPf_tlam_none _ _ _ _ _ _ hnot]; simp [toPf]
                          | cons _ _ => simp [hoSubstList, toPf]
                      | nil => simp [hoSubstList, toPf]
                    · rw [pf_open_app_none _ _ _ _ _ f _ hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8,
                          pf_open_app_none _ _ _ _ _ f _ hf1 hf2 hf3 hf4 hf5 hf6 hf7 hf8]
  | .code _, _, _, _, _, _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _, _, _, _, _, _
  | .name _, _, _, _, _, _, _, _, _, _, _, _ | .var _, _, _, _, _, _, _, _, _, _, _, _
  | .loc _, _, _, _, _, _, _, _, _, _, _, _ | .fresh _, _, _, _, _, _, _, _, _, _, _, _
  | .lam _, _, _, _, _, _, _, _, _, _, _, _ => by simp [hoSubst, toPf]
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-! ## Exact capture-avoiding substitution lemmas (`tpInst`, `tmTInst`, `tmInst`) -/

theorem toTp_subst_tp (bp : BasePolicy) :
    ∀ (t : TTerm) (pre : List BKind) (ds : List Nat) (A : TTerm) (a b : Tp),
      locallyClosed (pre.length + 1) t = true →
      locallyClosed 0 A = true →
      toTp bp [] ds A = some a →
      toTp bp (pre ++ [.tp]) ds t = some b →
      toTp bp pre ds (hoSubst (hoInstMap pre.length A) t) = some (tpInst (countKind .tp pre) a b)
  | .bvar i, pre, ds, A, a, b, hlc, hlcA, hA, ht => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp only [toTp, lookupBVar_append_lt .tp pre [.tp] h1, Option.map_eq_some_iff] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        have hlt := lookupBVar_lt hc
        simp [h1, toTp, hc, tpInst, UNat.toNat_ofNat, hlt]
      · have h2 : i = pre.length := by omega
        subst h2
        simp only [toTp, lookupBVar_append_eq, beq_self_eq_true, ↓reduceIte,
          Option.map_some, Option.some.injEq] at ht
        subst ht
        have hl := toTp_lift_bstack bp A [] pre ds a hlcA hA
        simp only [List.nil_append, countKind] at hl
        simp [hl, tpInst, UNat.toNat_ofNat]
  | .app f args, pre, ds, A, a, b, hlc, hlcA, hA, ht => by
      unfold toTp at ht
      split at ht
      · next k =>
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨p, hp, rfl⟩ := ht
          simp only [hoSubst, hoSubstList, toTp, hp, Option.map_some, tpInst,
            UNat.toNat_ofNat, countKind_append, countKind, beq_self_eq_true, ↓reduceIte]
          have h1 : ¬ (countKind .tp pre + (1 + 0) + p < countKind .tp pre) := by omega
          have h2 : ¬ (countKind .tp pre + (1 + 0) + p = countKind .tp pre) := by omega
          simp only [h1, h2, ↓reduceIte, Option.some.injEq]
          congr 1; exact congrArg UNat.ofNat (by omega)
      · simp only [Option.some.injEq] at ht; subst ht; simp [hoSubst, hoSubstList, toTp, tpInst]
      · next i =>
          cases hok : bp.baseOk i with
          | false => rw [hok] at ht; simp at ht
          | true =>
              rw [hok] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have ⟨hok', hidx'⟩ := bp.baseIdx_subst_of_ok (S := hoInstMap pre.length A) hok
              simp [hoSubst, hoSubstList, toTp, hok', hidx', tpInst]
      · next x y =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hx : toTp bp (pre ++ [.tp]) ds x <;> cases hy : toTp bp (pre ++ [.tp]) ds y <;>
            simp_all
          subst b
          simp only [hoSubst, hoSubstList, toTp]
          rw [toTp_subst_tp bp x pre ds A a _ hlc.1 hlcA hA hx,
              toTp_subst_tp bp y pre ds A a _ hlc.2 hlcA hA hy]
          rfl
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcA), toTp]
          have ih := toTp_subst_tp bp body (.tp :: pre) ds A a b' hlc hlcA hA
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tp pre = countKind .tp pre + 1 := by omega
          simp [tpInst, hc]
      · cases ht
  | .code _, _, _, _, _, _, _, _, _, ht | .str _, _, _, _, _, _, _, _, _, ht
  | .name _, _, _, _, _, _, _, _, _, ht | .var _, _, _, _, _, _, _, _, _, ht
  | .loc _, _, _, _, _, _, _, _, _, ht | .fresh _, _, _, _, _, _, _, _, _, ht
  | .lam _, _, _, _, _, _, _, _, _, ht => by simp [toTp] at ht
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_subst_tp (bp : BasePolicy) :
    ∀ (t : TTerm) (pre : List BKind) (ds gs : List Nat) (A : TTerm) (a : Tp) (m : Tm),
      locallyClosed (pre.length + 1) t = true →
      locallyClosed 0 A = true →
      toTp bp [] ds A = some a →
      toTm bp (pre ++ [.tp]) ds gs t = some m →
      toTm bp pre ds gs (hoSubst (hoInstMap pre.length A) t) = some (tmTInst (countKind .tp pre) a m)
  | .bvar i, pre, ds, gs, A, a, m, hlc, _, _, ht => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp only [toTm, lookupBVar_append_lt .tm pre [.tp] h1, Option.map_eq_some_iff] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        simp [h1, toTm, hc, tmTInst]
      · have h2 : i = pre.length := by omega
        subst h2
        simp [toTm, lookupBVar_append_eq] at ht
  | .app f args, pre, ds, gs, A, a, m, hlc, hlcA, hA, ht => by
      unfold toTm at ht
      split at ht
      · next k =>
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨p, hp, rfl⟩ := ht
          simp [hoSubst, hoSubstList, toTm, hp, countKind_append, countKind, tmTInst]
      · next i =>
          cases hg : isGroundIdx i with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg, tmTInst]
      · next c =>
          cases hg : isGroundIdx c with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 c = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg, tmTInst]
      · next fn u =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tp]) ds gs fn <;>
            cases hu : toTm bp (pre ++ [.tp]) ds gs u <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tp bp fn pre ds gs A a _ hlc.1 hlcA hA hf,
              toTm_subst_tp bp u pre ds gs A a _ hlc.2 hlcA hA hu]
          rfl
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tp]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tp])) ds gs body <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcA), toTm]
          rw [toTp_subst_tp bp ty pre ds A a _ hlc.1 hlcA hA hty]
          have ih := toTm_subst_tp bp body (.tm :: pre) ds gs A a _ hlc.2 hlcA hA
            (by simpa [List.cons_append] using hb)
          have hct : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          simp only [List.length_cons, hct] at ih
          rw [ih]; rfl
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp (pre ++ [.tp]) ds gs p <;>
            cases hq : toTm bp (pre ++ [.tp]) ds gs q <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tp bp p pre ds gs A a _ hlc.1 hlcA hA hp,
              toTm_subst_tp bp q pre ds gs A a _ hlc.2 hlcA hA hq]
          rfl
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tp]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tp])) ds gs body <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcA), toTm]
          rw [toTp_subst_tp bp ty pre ds A a _ hlc.1 hlcA hA hty]
          have ih := toTm_subst_tp bp body (.tm :: pre) ds gs A a _ hlc.2 hlcA hA
            (by simpa [List.cons_append] using hb)
          have hct : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          simp only [List.length_cons, hct] at ih
          rw [ih]; rfl
      · next fn ty =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tp]) ds gs fn <;>
            cases hty : toTp bp (pre ++ [.tp]) ds ty <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tp bp fn pre ds gs A a _ hlc.1 hlcA hA hf,
              toTp_subst_tp bp ty pre ds A a _ hlc.2 hlcA hA hty]
          rfl
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcA), toTm]
          have ih := toTm_subst_tp bp body (.tp :: pre) ds gs A a b' hlc hlcA hA
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tp pre = countKind .tp pre + 1 := by omega
          simp [tmTInst, hc]
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcA), toTm]
          have ih := toTm_subst_tp bp body (.tp :: pre) ds gs A a b' hlc hlcA hA
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tp pre = countKind .tp pre + 1 := by omega
          simp [tmTInst, hc]
      · cases ht
  | .code _, _, _, _, _, _, _, _, _, _, ht | .str _, _, _, _, _, _, _, _, _, _, ht
  | .name _, _, _, _, _, _, _, _, _, _, ht | .var _, _, _, _, _, _, _, _, _, _, ht
  | .loc _, _, _, _, _, _, _, _, _, _, ht | .fresh _, _, _, _, _, _, _, _, _, _, ht
  | .lam _, _, _, _, _, _, _, _, _, _, ht => by simp [toTm] at ht
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTp_subst_tm_noop (bp : BasePolicy) :
    ∀ (t : TTerm) (pre : List BKind) (ds : List Nat) (U : TTerm) (a : Tp),
      locallyClosed (pre.length + 1) t = true →
      locallyClosed 0 U = true →
      toTp bp (pre ++ [.tm]) ds t = some a →
      toTp bp pre ds (hoSubst (hoInstMap pre.length U) t) = some a
  | .bvar i, pre, ds, U, a, hlc, _, ht => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp only [toTp, lookupBVar_append_lt .tp pre [.tm] h1, Option.map_eq_some_iff] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        simp [h1, toTp, hc]
      · have h2 : i = pre.length := by omega
        subst h2
        simp [toTp, lookupBVar_append_eq] at ht
  | .app f args, pre, ds, U, a, hlc, hlcU, ht => by
      unfold toTp at ht
      split at ht
      · next k =>
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨p, hp, rfl⟩ := ht
          simp [hoSubst, hoSubstList, toTp, hp, countKind_append, countKind]
      · simp only [Option.some.injEq] at ht; subst ht; simp [hoSubst, hoSubstList, toTp]
      · next i =>
          cases hok : bp.baseOk i with
          | false => rw [hok] at ht; simp at ht
          | true =>
              rw [hok] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have ⟨hok', hidx'⟩ := bp.baseIdx_subst_of_ok (S := hoInstMap pre.length U) hok
              simp [hoSubst, hoSubstList, toTp, hok', hidx']
      · next x y =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hx : toTp bp (pre ++ [.tm]) ds x <;> cases hy : toTp bp (pre ++ [.tm]) ds y <;>
            simp_all
          subst a
          simp only [hoSubst, hoSubstList, toTp]
          rw [toTp_subst_tm_noop bp x pre ds U _ hlc.1 hlcU hx,
              toTp_subst_tm_noop bp y pre ds U _ hlc.2 hlcU hy]
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTp]
          have ih := toTp_subst_tm_noop bp body (.tp :: pre) ds U b' hlc hlcU
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons] at ih
          rw [ih]; rfl
      · cases ht
  | .code _, _, _, _, _, _, _, ht | .str _, _, _, _, _, _, _, ht
  | .name _, _, _, _, _, _, _, ht | .var _, _, _, _, _, _, _, ht
  | .loc _, _, _, _, _, _, _, ht | .fresh _, _, _, _, _, _, _, ht
  | .lam _, _, _, _, _, _, _, ht => by simp [toTp] at ht
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem toTm_subst_tm_closed (bp : BasePolicy) :
    ∀ (t : TTerm) (pre : List BKind) (ds gs : List Nat) (U : TTerm) (m : Tm),
      locallyClosed (pre.length + 1) t = true →
      locallyClosed 0 U = true →
      tmFv m ≤ countKind .tm pre →
      toTm bp (pre ++ [.tm]) ds gs t = some m →
      toTm bp pre ds gs (hoSubst (hoInstMap pre.length U) t) = some m
  | .bvar i, pre, ds, gs, U, m, hlc, _, hfv, ht => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp only [toTm, lookupBVar_append_lt .tm pre [.tm] h1, Option.map_eq_some_iff] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        simp [h1, toTm, hc]
      · have h2 : i = pre.length := by omega
        subst h2
        simp only [toTm, lookupBVar_append_eq, beq_self_eq_true, ↓reduceIte,
          Option.map_some, Option.some.injEq] at ht
        subst ht
        simp only [tmFv, UNat.toNat_ofNat] at hfv; omega
  | .app f args, pre, ds, gs, U, m, hlc, hlcU, hfv, ht => by
      unfold toTm at ht
      split at ht
      · next k =>
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨p, hp, rfl⟩ := ht
          simp only [tmFv, UNat.toNat_ofNat, countKind_append, countKind,
            beq_self_eq_true, ↓reduceIte] at hfv
          omega
      · next i =>
          cases hg : isGroundIdx i with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg]
      · next c =>
          cases hg : isGroundIdx c with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 c = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg]
      · next fn u =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tm]) ds gs fn <;>
            cases hu : toTm bp (pre ++ [.tm]) ds gs u <;> simp_all
          subst m
          simp only [tmFv, Nat.max_le] at hfv
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tm_closed bp fn pre ds gs U _ hlc.1 hlcU hfv.1 hf,
              toTm_subst_tm_closed bp u pre ds gs U _ hlc.2 hlcU hfv.2 hu]
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tm]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tm])) ds gs body <;> simp_all
          subst m
          simp only [tmFv] at hfv
          rename_i ty' body'
          have hfv' : tmFv body' ≤ countKind .tm (.tm :: pre) := by simp [countKind]; omega
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          rw [toTp_subst_tm_noop bp ty pre ds U _ hlc.1 hlcU hty]
          have ih := toTm_subst_tm_closed bp body (.tm :: pre) ds gs U body' hlc.2 hlcU hfv'
            (by simpa [List.cons_append] using hb)
          simp only [List.length_cons] at ih
          rw [ih]
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp (pre ++ [.tm]) ds gs p <;>
            cases hq : toTm bp (pre ++ [.tm]) ds gs q <;> simp_all
          subst m
          simp only [tmFv, Nat.max_le] at hfv
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tm_closed bp p pre ds gs U _ hlc.1 hlcU hfv.1 hp,
              toTm_subst_tm_closed bp q pre ds gs U _ hlc.2 hlcU hfv.2 hq]
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tm]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tm])) ds gs body <;> simp_all
          subst m
          simp only [tmFv] at hfv
          rename_i ty' body'
          have hfv' : tmFv body' ≤ countKind .tm (.tm :: pre) := by simp [countKind]; omega
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          rw [toTp_subst_tm_noop bp ty pre ds U _ hlc.1 hlcU hty]
          have ih := toTm_subst_tm_closed bp body (.tm :: pre) ds gs U body' hlc.2 hlcU hfv'
            (by simpa [List.cons_append] using hb)
          simp only [List.length_cons] at ih
          rw [ih]
      · next fn ty =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tm]) ds gs fn <;>
            cases hty : toTp bp (pre ++ [.tm]) ds ty <;> simp_all
          subst m
          simp only [tmFv] at hfv
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tm_closed bp fn pre ds gs U _ hlc.1 hlcU hfv hf,
              toTp_subst_tm_noop bp ty pre ds U _ hlc.2 hlcU hty]
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [tmFv] at hfv
          have hfv' : tmFv b' ≤ countKind .tm (.tp :: pre) := by simp [countKind]; omega
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          have ih := toTm_subst_tm_closed bp body (.tp :: pre) ds gs U b' hlc hlcU hfv'
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons] at ih
          rw [ih]; rfl
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [tmFv] at hfv
          have hfv' : tmFv b' ≤ countKind .tm (.tp :: pre) := by simp [countKind]; omega
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          have ih := toTm_subst_tm_closed bp body (.tp :: pre) ds gs U b' hlc hlcU hfv'
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons] at ih
          rw [ih]; rfl
      · cases ht
  | .code _, _, _, _, _, _, _, _, _, ht | .str _, _, _, _, _, _, _, _, _, ht
  | .name _, _, _, _, _, _, _, _, _, ht | .var _, _, _, _, _, _, _, _, _, ht
  | .loc _, _, _, _, _, _, _, _, _, ht | .fresh _, _, _, _, _, _, _, _, _, ht
  | .lam _, _, _, _, _, _, _, _, _, ht => by simp [toTm] at ht
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem tmInst_noop_of_fv_le (d : Nat) (u : Tm) :
    ∀ (m : Tm), tmFv m ≤ d → tmInst d u m = m
  | .db i, h => by simp only [tmFv] at h; simp [tmInst, show i.toNat < d by omega]
  | .named _, _ | .prim _, _ => rfl
  | .app f x, h => by
      simp only [tmFv, Nat.max_le] at h
      simp [tmInst, tmInst_noop_of_fv_le d u f h.1, tmInst_noop_of_fv_le d u x h.2]
  | .imp p q, h => by
      simp only [tmFv, Nat.max_le] at h
      simp [tmInst, tmInst_noop_of_fv_le d u p h.1, tmInst_noop_of_fv_le d u q h.2]
  | .lam _ b, h | .all _ b, h => by
      simp only [tmFv] at h
      simp [tmInst, tmInst_noop_of_fv_le (d + 1) u b (by omega)]
  | .typeApp f _, h | .typeLam b, h | .typeAll b, h => by
      simp only [tmFv] at h
      simp [tmInst, tmInst_noop_of_fv_le d u _ h]

/-- Term substitution commutes with `toTm` on every protected (`tmBindClosed`) body. -/
theorem toTm_subst_tm (bp : BasePolicy) :
    ∀ (t : TTerm) (pre : List BKind) (ds gs : List Nat) (U : TTerm) (u m : Tm),
      countKind .tp pre = 0 →
      tmBindClosed m = true →
      locallyClosed (pre.length + 1) t = true →
      locallyClosed 0 U = true →
      toTm bp [] ds gs U = some u →
      toTm bp (pre ++ [.tm]) ds gs t = some m →
      toTm bp pre ds gs (hoSubst (hoInstMap pre.length U) t) = some (tmInst (countKind .tm pre) u m)
  | .bvar i, pre, ds, gs, U, u, m, htp0, _, hlc, hlcU, hU, ht => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp only [hoSubst, hoInstMap]
      by_cases h1 : i < pre.length
      · simp only [toTm, lookupBVar_append_lt .tm pre [.tm] h1, Option.map_eq_some_iff] at ht
        obtain ⟨c, hc, rfl⟩ := ht
        have hlt := lookupBVar_lt hc
        simp [h1, toTm, hc, tmInst, UNat.toNat_ofNat, hlt]
      · have h2 : i = pre.length := by omega
        subst h2
        simp only [toTm, lookupBVar_append_eq, beq_self_eq_true, ↓reduceIte,
          Option.map_some, Option.some.injEq] at ht
        subst ht
        have hl := toTm_lift_bstack_tmOnly bp U [] pre ds gs u htp0 hlcU hU
        simp only [List.nil_append, countKind] at hl
        simp [hl, tmInst, UNat.toNat_ofNat]
  | .app f args, pre, ds, gs, U, u, m, htp0, hbc, hlc, hlcU, hU, ht => by
      unfold toTm at ht
      split at ht
      · next k =>
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨p, hp, rfl⟩ := ht
          simp only [hoSubst, hoSubstList, toTm, hp, Option.map_some, tmInst,
            UNat.toNat_ofNat, countKind_append, countKind, beq_self_eq_true, ↓reduceIte]
          have h1 : ¬ (countKind .tm pre + (1 + 0) + p < countKind .tm pre) := by omega
          have h2 : ¬ (countKind .tm pre + (1 + 0) + p = countKind .tm pre) := by omega
          simp only [h1, h2, ↓reduceIte, Option.some.injEq]
          congr 1; exact congrArg UNat.ofNat (by omega)
      · next i =>
          cases hg : isGroundIdx i with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg, tmInst]
      · next c =>
          cases hg : isGroundIdx c with
          | false => rw [hg] at ht; simp at ht
          | true =>
              rw [hg] at ht; simp only [↓reduceIte, Option.some.injEq] at ht; subst ht
              have hlc0 : locallyClosed 0 c = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
              simp [hoSubst, hoSubstList, hoSubst_closed0 hlc0, toTm, hg, tmInst]
      · next fn x =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tm]) ds gs fn <;>
            cases hx : toTm bp (pre ++ [.tm]) ds gs x <;> simp_all
          subst m
          simp only [tmBindClosed, Bool.and_eq_true] at hbc
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tm bp fn pre ds gs U u _ htp0 hbc.1 hlc.1 hlcU hU hf,
              toTm_subst_tm bp x pre ds gs U u _ htp0 hbc.2 hlc.2 hlcU hU hx]
          rfl
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tm]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tm])) ds gs body <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          rw [toTp_subst_tm_noop bp ty pre ds U _ hlc.1 hlcU hty]
          rename_i ty' body'
          have htp0' : countKind .tp (.tm :: pre) = 0 := by simp [countKind, htp0]
          have ih := toTm_subst_tm bp body (.tm :: pre) ds gs U u body' htp0' hbc hlc.2 hlcU hU
            (by simpa [List.cons_append] using hb)
          simp only [List.length_cons, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tm pre = countKind .tm pre + 1 := by omega
          simp [tmInst, hc]
      · next p q =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hp : toTm bp (pre ++ [.tm]) ds gs p <;>
            cases hq : toTm bp (pre ++ [.tm]) ds gs q <;> simp_all
          subst m
          simp only [tmBindClosed, Bool.and_eq_true] at hbc
          simp only [hoSubst, hoSubstList, toTm]
          rw [toTm_subst_tm bp p pre ds gs U u _ htp0 hbc.1 hlc.1 hlcU hU hp,
              toTm_subst_tm bp q pre ds gs U u _ htp0 hbc.2 hlc.2 hlcU hU hq]
          rfl
      · next ty body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hty : toTp bp (pre ++ [.tm]) ds ty <;>
            cases hb : toTm bp (.tm :: (pre ++ [.tm])) ds gs body <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          rw [toTp_subst_tm_noop bp ty pre ds U _ hlc.1 hlcU hty]
          rename_i ty' body'
          have htp0' : countKind .tp (.tm :: pre) = 0 := by simp [countKind, htp0]
          have ih := toTm_subst_tm bp body (.tm :: pre) ds gs U u body' htp0' hbc hlc.2 hlcU hU
            (by simpa [List.cons_append] using hb)
          simp only [List.length_cons, countKind, beq_self_eq_true, ↓reduceIte] at ih
          rw [ih]
          have hc : 1 + countKind .tm pre = countKind .tm pre + 1 := by omega
          simp [tmInst, hc]
      · next fn ty =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          cases hf : toTm bp (pre ++ [.tm]) ds gs fn <;>
            cases hty : toTp bp (pre ++ [.tm]) ds ty <;> simp_all
          subst m
          simp only [hoSubst, hoSubstList, toTm]
          rename_i fn' ty'
          rw [toTm_subst_tm bp fn pre ds gs U u fn' htp0 hbc hlc.1 hlcU hU hf,
              toTp_subst_tm_noop bp ty pre ds U _ hlc.2 hlcU hty]
          rfl
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          have hfv : tmFv b' ≤ countKind .tm (.tp :: pre) := by omega
          have ih := toTm_subst_tm_closed bp body (.tp :: pre) ds gs U b' hlc hlcU hfv
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons] at ih
          rw [ih]
          simp [tmInst, tmInst_noop_of_fv_le (countKind .tm pre) u b' (by omega)]
      · next body =>
          simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
          simp only [Option.map_eq_some_iff] at ht
          obtain ⟨b', hb', rfl⟩ := ht
          simp only [tmBindClosed, Bool.and_eq_true, beq_iff_eq] at hbc
          simp only [hoSubst, hoSubstList, hoSubst_congr (hoUpS_hoInstMap hlcU), toTm]
          have hfv : tmFv b' ≤ countKind .tm (.tp :: pre) := by omega
          have ih := toTm_subst_tm_closed bp body (.tp :: pre) ds gs U b' hlc hlcU hfv
            (by simpa [List.cons_append] using hb')
          simp only [List.length_cons] at ih
          rw [ih]
          simp [tmInst, tmInst_noop_of_fv_le (countKind .tm pre) u b' (by omega)]
      · cases ht
  | .code _, _, _, _, _, _, _, _, _, _, _, _, ht | .str _, _, _, _, _, _, _, _, _, _, _, _, ht
  | .name _, _, _, _, _, _, _, _, _, _, _, _, ht | .var _, _, _, _, _, _, _, _, _, _, _, _, ht
  | .loc _, _, _, _, _, _, _, _, _, _, _, _, ht | .fresh _, _, _, _, _, _, _, _, _, _, _, _, ht
  | .lam _, _, _, _, _, _, _, _, _, _, _, _, ht => by simp [toTm] at ht
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-! ## Context-indexed `SDerivable` soundness -/

/-- Context-indexed premise validity for a motive `M : List (Fam × J) → J → Prop`. -/
def PremHoldsCtx {Fam J : Type} [DecidableEq Fam]
    (M : List (Fam × J) → J → Prop) : List (Fam × J) → ScopedPrem Fam J → Prop
  | Γ, .req j => M Γ j
  | Γ, .withAssump f a p => PremHoldsCtx M ((f, a) :: Γ) p
  | Γ, .reset fs p => PremHoldsCtx M (resetFams fs Γ) p
  | Γ, .empty fs => ∀ e ∈ Γ, e.1 ∉ fs
  | Γ, .all p => ∃ L : List Nat, ∀ x, x ∉ L → PremHoldsCtx M Γ (p x)

mutual
/-- Context-sensitive induction/soundness for `TCalcSpec.Theory.SDerivable`. -/
theorem sderivable_sound_ctx {Fam J : Type} [DecidableEq Fam]
    {R : ScopedInst Fam J → Prop} {M : List (Fam × J) → J → Prop}
    (hAssump : ∀ Γ f j, (f, j) ∈ Γ → M Γ j)
    (hRule : ∀ Γ r, R r → (∀ p ∈ r.prems, PremHoldsCtx M Γ p) → M Γ r.concl)
    {Γ : List (Fam × J)} {j : J} (h : SDerivable R Γ j) : M Γ j :=
  match h with
  | .assumption hm => hAssump _ _ _ hm
  | .rule hr hp => hRule _ _ hr (fun p hpm => sprem_sound_ctx hAssump hRule (hp p hpm))

theorem sprem_sound_ctx {Fam J : Type} [DecidableEq Fam]
    {R : ScopedInst Fam J → Prop} {M : List (Fam × J) → J → Prop}
    (hAssump : ∀ Γ f j, (f, j) ∈ Γ → M Γ j)
    (hRule : ∀ Γ r, R r → (∀ p ∈ r.prems, PremHoldsCtx M Γ p) → M Γ r.concl) :
    ∀ {Γ : List (Fam × J)} {p : ScopedPrem Fam J}, SPremDerivable R Γ p →
      PremHoldsCtx M Γ p
  | _, .req _, .req hj => sderivable_sound_ctx hAssump hRule hj
  | _, .withAssump _ _ _, .withAssump hq => by dsimp only [PremHoldsCtx]; exact sprem_sound_ctx hAssump hRule hq
  | _, .reset _ _, .reset hq => by dsimp only [PremHoldsCtx]; exact sprem_sound_ctx hAssump hRule hq
  | _, .empty _, .empty hem => hem
  | _, .all _, .all L hq => ⟨L, fun x hx => sprem_sound_ctx hAssump hRule (hq x hx)⟩
end

/-- Existence of a natural number strictly larger than every element of a finite list. -/
def freshAbove (bound : Nat) (avoid : List Nat) : Nat :=
  avoid.foldl Nat.max bound + 1

theorem le_freshAbove (bound : Nat) (avoid : List Nat) : bound ≤ freshAbove bound avoid := by
  unfold freshAbove
  have h : ∀ (acc : Nat) (xs : List Nat), acc ≤ xs.foldl Nat.max acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => exact Nat.le_refl _
    | cons y ys ih =>
        simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  have := h bound avoid
  omega

theorem not_mem_freshAbove (bound : Nat) (avoid : List Nat) : freshAbove bound avoid ∉ avoid := by
  unfold freshAbove
  have h : ∀ (acc : Nat) (xs : List Nat) (x : Nat), x ∈ xs → x ≤ xs.foldl Nat.max acc := by
    intro acc xs
    induction xs generalizing acc with
    | nil => intro _ hx; cases hx
    | cons y ys ih =>
        intro x hx
        simp only [List.foldl_cons]
        rcases List.mem_cons.mp hx with rfl | hmem
        · have hle : ∀ (a : Nat) (zs : List Nat), a ≤ zs.foldl Nat.max a := by
            intro a zs; induction zs generalizing a with
            | nil => exact Nat.le_refl _
            | cons z zs' ihz => exact Nat.le_trans (Nat.le_max_left _ _) (ihz _)
          exact Nat.le_trans (Nat.le_max_right _ _) (hle _ ys)
        · exact ih _ x hmem
  intro hmem
  have := h bound avoid _ hmem
  omega

/-! ## Megalodon typing, WHNF, acyclicity, and normal-form helper bridges -/

/-- Weakening `TmInferEnv` by appending extra term-variable bindings on the right. -/
theorem tmInferEnv_append {env : TermEnv} {d : UNat} {ts₁ ts₂ : TpList} {m : Tm} {a : Tp}
    (h : TmInferEnv env d ts₁ m a) : TmInferEnv env d (tpsAppendFn ts₁ ts₂) m a := by
  induction h generalizing ts₂ with
  | db hn => exact .db (tpsNth_iff.mpr (tpsNth_append_left (tpsNth_iff.mp hn)))
  | prim hp => exact .prim hp
  | named hg hi => exact .named hg hi
  | app _ _ ihf ihx => exact .app ihf ihx
  | typeApp hp _ hinst ih => exact .typeApp hp ih hinst
  | lam hp _ ih => exact .lam hp ih
  | typeLam hsh _ ih =>
      apply TmInferEnv.typeLam (tpsShift1_iff.mpr rfl)
      rw [tpsShift1_iff.mp hsh] at ih
      simpa [tpsShift1_append] using ih (ts₂ := tpsShift1Fn ts₂)
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ih => exact .all hp ih

theorem tmInferEnv_weaken_nil {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmInferEnv env d .nil m a) : TmInferEnv env d ts m a := by
  simpa [tpsAppendFn] using tmInferEnv_append (ts₂ := ts) h

theorem tpPoly_of_tpPlain {d : UNat} {a : Tp} (h : TpPlain d a .t) : TpPoly d a .t := by
  cases a with
  | var _ => exact .var h
  | prop => exact .prop
  | base _ => exact .base
  | arr _ _ => exact .arr h
  | all _ =>
      have := tpPlain_iff.mp h
      simp [tpPlain] at this

theorem tmIsPropEnv_of_tmInferEnv {env : TermEnv} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmInferEnv env d ts m .prop) : TmIsPropEnv env d ts m := by
  cases m with
  | db _ => exact .db h
  | named _ => exact .named h
  | prim _ => exact .prim h
  | app _ _ => exact .app h
  | lam _ _ => exact .lam h
  | imp _ _ => exact .imp h
  | all _ _ => exact .all h
  | typeApp _ _ => exact .typeApp h
  | typeLam _ => exact .typeLam h
  | typeAll _ => cases h

theorem whnfHead_imp (tt : TermTrie) (p q : Tm) :
    WhnfHead tt (.imp p q) (.imp p q) :=
  .mk (.mk .imp) .imp .imp

theorem whnfHead_all (tt : TermTrie) (a : Tp) (b : Tm) :
    WhnfHead tt (.all a b) (.all a b) :=
  .mk (.mk .all) .all .all

theorem whnfHead_typeAll (tt : TermTrie) (b : Tm) :
    WhnfHead tt (.typeAll b) (.tall b) :=
  .mk (.mk .typeAll) .tall .tall

/-- Exact `TmNf m m` reflexivity from `isBetaNormal m = true ∧ isEtaFree m = true` is proved
    directly for the universal-wildcard normal-form predicate `TermIsNf`. -/
inductive TermIsNf : TTerm → Prop where
  | var (x : TTerm) : TermIsNf (.app "fv" [x])
  | prim (i : TTerm) : TermIsNf (.app "Prim" [i])
  | const (c : TTerm) : TermIsNf (.app "Named" [c])
  | app {f u : TTerm} (hno : ∀ A b, f ≠ .app "Lam" [A, b])
      (hf : TermIsNf f) (hu : TermIsNf u) : TermIsNf (.app "App" [f, u])
  | tapp {f A : TTerm} (hno : ∀ b, f ≠ .app "TypeLam" [b])
      (hf : TermIsNf f) : TermIsNf (.app "TypeApp" [f, A])
  | imp {p q : TTerm} (hp : TermIsNf p) (hq : TermIsNf q) : TermIsNf (.app "Imp" [p, q])
  | all {A b : TTerm} (L : List Nat) (hlc : locallyClosed 1 b = true)
      (hb : ∀ k, k ∉ L → TermIsNf (hoSubst (hoInstMap 0 (freshAtom k)) b)) :
      TermIsNf (.app "All" [A, .lam b])
  | tall {b : TTerm} (L : List Nat) (hlc : locallyClosed 1 b = true)
      (hb : ∀ k, k ∉ L → TermIsNf (hoSubst (hoInstMap 0 (freshAtom k)) b)) :
      TermIsNf (.app "TypeAll" [.lam b])
  | lam {A b : TTerm} (hnoeta : ∀ f : TTerm, locallyClosed 0 f = true →
        b ≠ .app "App" [hoRen Nat.succ f, .bvar 0])
      (L : List Nat) (hlc : locallyClosed 1 b = true)
      (hb : ∀ k, k ∉ L → TermIsNf (hoSubst (hoInstMap 0 (freshAtom k)) b)) :
      TermIsNf (.app "Lam" [A, .lam b])
  | tlam {b : TTerm} (hnoeta : ∀ f : TTerm, locallyClosed 0 f = true →
        b ≠ .app "TypeApp" [hoRen Nat.succ f, .bvar 0])
      (L : List Nat) (hlc : locallyClosed 1 b = true)
      (hb : ∀ k, k ∉ L → TermIsNf (hoSubst (hoInstMap 0 (freshAtom k)) b)) :
      TermIsNf (.app "TypeLam" [.lam b])

mutual
/-- Lower every bound index `> d` by 1, failing iff `.bvar d` occurs free. -/
def dropBVar (d : Nat) : TTerm → Option TTerm
  | .bvar i =>
      if i < d then some (.bvar i)
      else if i = d then none
      else some (.bvar (i - 1))
  | .lam b => (dropBVar (d + 1) b).map .lam
  | .app f args => (dropBVarList d args).map (.app f)
  | t => some t

def dropBVarList (d : Nat) : List TTerm → Option (List TTerm)
  | [] => some []
  | t :: ts =>
      match dropBVar d t, dropBVarList d ts with
      | some t', some ts' => some (t' :: ts')
      | _, _ => none
end

/-- Lifting renaming skipping index `d`. -/
def liftAt (d i : Nat) : Nat := if i < d then i else i + 1

theorem hoUp_liftAt (d i : Nat) : hoUp (liftAt d) i = liftAt (d + 1) i := by
  cases i with
  | zero => simp [hoUp, liftAt]
  | succ m =>
      simp only [hoUp, liftAt]
      by_cases h : m < d <;> simp [h, show m + 1 < d + 1 ↔ m < d by omega]

mutual
theorem hoRen_congr {F₁ F₂ : Nat → Nat} (h : ∀ i, F₁ i = F₂ i) :
    ∀ t : TTerm, hoRen F₁ t = hoRen F₂ t
  | .bvar i => congrArg TCalcSpec.Term.bvar (h i)
  | .lam b => by
      simp only [hoRen]; congr 1
      apply hoRen_congr; intro j; cases j <;> simp [hoUp, h]
  | .app _ args => by simp only [hoRen]; congr 1; exact hoRenList_congr h args
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoRenList_congr {F₁ F₂ : Nat → Nat} (h : ∀ i, F₁ i = F₂ i) :
    ∀ ts : List TTerm, hoRenList F₁ ts = hoRenList F₂ ts
  | [] => rfl
  | t :: ts => by simp [hoRenList, hoRen_congr h t, hoRenList_congr h ts]
end

mutual
theorem dropBVar_spec : ∀ (d : Nat) (t f : TTerm),
    dropBVar d t = some f →
    hoRen (liftAt d) f = t ∧ (locallyClosed (d + 1) t = true → locallyClosed d f = true)
  | d, .bvar i, f, h => by
      simp only [dropBVar] at h
      by_cases h1 : i < d
      · simp only [h1, ↓reduceIte, Option.some.injEq] at h; subst h
        exact ⟨by simp [hoRen, liftAt, h1], fun _ => by simp [locallyClosed, h1]⟩
      · by_cases h2 : i = d
        · simp [h2] at h
        · simp only [h1, h2, ↓reduceIte, Option.some.injEq] at h; subst h
          have hge : ¬ (i - 1 < d) := by omega
          refine ⟨by simp [hoRen, liftAt, hge]; omega, fun hlc => ?_⟩
          simp only [locallyClosed, decide_eq_true_eq] at hlc ⊢; omega
  | d, .lam b, f, h => by
      simp only [dropBVar, Option.map_eq_some_iff] at h
      obtain ⟨b', hb', rfl⟩ := h
      obtain ⟨hr, hlc⟩ := dropBVar_spec (d + 1) b b' hb'
      exact ⟨by simp only [hoRen]; congr 1; rw [hoRen_congr (hoUp_liftAt d), hr], hlc⟩
  | d, .app fn args, f, h => by
      simp only [dropBVar, Option.map_eq_some_iff] at h
      obtain ⟨args', hargs', rfl⟩ := h
      obtain ⟨hr, hlc⟩ := dropBVarList_spec d args args' hargs'
      exact ⟨by simp [hoRen, hr], hlc⟩
  | _, .code _, _, h | _, .str _, _, h | _, .name _, _, h
  | _, .var _, _, h | _, .loc _, _, h | _, .fresh _, _, h => by
      simp only [dropBVar, Option.some.injEq] at h; subst h; exact ⟨rfl, fun h => h⟩

theorem dropBVarList_spec : ∀ (d : Nat) (ts fs : List TTerm),
    dropBVarList d ts = some fs →
    hoRenList (liftAt d) fs = ts ∧ (locallyClosedList (d + 1) ts = true → locallyClosedList d fs = true)
  | _, [], fs, h => by simp only [dropBVarList, Option.some.injEq] at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | d, t :: ts, fs, h => by
      simp only [dropBVarList] at h
      cases ht : dropBVar d t with
      | none => rw [ht] at h; cases h
      | some t' =>
          cases hts : dropBVarList d ts with
          | none => rw [ht, hts] at h; cases h
          | some ts' =>
              rw [ht, hts] at h; cases h
              obtain ⟨hr1, hl1⟩ := dropBVar_spec d t t' ht
              obtain ⟨hr2, hl2⟩ := dropBVarList_spec d ts ts' hts
              refine ⟨by simp [hoRenList, hr1, hr2], fun hlc => ?_⟩
              simp only [locallyClosedList, Bool.and_eq_true] at hlc ⊢
              exact ⟨hl1 hlc.1, hl2 hlc.2⟩
end

mutual
theorem dropBVar_of_locallyClosed : ∀ (d : Nat) (t : TTerm),
    locallyClosed d t = true → dropBVar d t = some t
  | d, .bvar i, h => by
      simp only [locallyClosed, decide_eq_true_eq] at h; simp [dropBVar, h]
  | d, .lam b, h => by
      simp only [dropBVar, dropBVar_of_locallyClosed (d + 1) b h]; rfl
  | d, .app _ args, h => by
      simp only [dropBVar, dropBVarList_of_locallyClosed d args h]; rfl
  | _, .code _, _ | _, .str _, _ | _, .name _, _
  | _, .var _, _ | _, .loc _, _ | _, .fresh _, _ => rfl

theorem dropBVarList_of_locallyClosed : ∀ (d : Nat) (ts : List TTerm),
    locallyClosedList d ts = true → dropBVarList d ts = some ts
  | _, [], _ => rfl
  | d, t :: ts, h => by
      simp only [locallyClosedList, Bool.and_eq_true] at h
      simp [dropBVarList, dropBVar_of_locallyClosed d t h.1, dropBVarList_of_locallyClosed d ts h.2]
end

theorem dropBVar_of_toTp_tm :
    ∀ (t : TTerm) (pre : List BKind) (ds : List Nat) (a : Tp),
      toTp .sorted (pre ++ [.tm]) ds t = some a →
      ∃ f, dropBVar pre.length t = some f
  | .bvar i, pre, _, _, h => by
      by_cases h1 : i < pre.length
      · exact ⟨.bvar i, by simp [dropBVar, h1]⟩
      · by_cases h2 : i = pre.length
        · subst h2; simp [toTp, lookupBVar_append_eq] at h
        · exact ⟨.bvar (i - 1), by simp [dropBVar, h1, h2]⟩
  | .app fn args, pre, ds, a, h => by
      unfold toTp at h
      split at h
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · next i =>
          cases hok : isGroundIdx i with
          | false => simp [BasePolicy.baseOk, hok] at h
          | true =>
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length i (locallyClosed_mono (Nat.zero_le _) i hlc0)
              exact ⟨.app "Base" [i], by simp [dropBVar, dropBVarList, hd]⟩
      · next x y =>
          cases hx : toTp .sorted (pre ++ [.tm]) ds x <;>
            cases hy : toTp .sorted (pre ++ [.tm]) ds y <;> simp_all
          obtain ⟨fx, hfx⟩ := dropBVar_of_toTp_tm x pre ds _ hx
          obtain ⟨fy, hfy⟩ := dropBVar_of_toTp_tm y pre ds _ hy
          exact ⟨.app "Arr" [fx, fy], by simp [dropBVar, dropBVarList, hfx, hfy]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', _⟩ := h
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTp_tm b (.tp :: pre) ds b'
            (by simpa [List.cons_append] using hb')
          exact ⟨.app "Forall" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · cases h
  | .code _, _, _, _, h | .str _, _, _, _, h | .name _, _, _, _, h
  | .var _, _, _, _, h | .loc _, _, _, _, h | .fresh _, _, _, _, h
  | .lam _, _, _, _, h => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem dropBVar_of_toTp_tpFree :
    ∀ (t : TTerm) (pre : List BKind) (ds : List Nat) (a : Tp),
      toTp .sorted (pre ++ [.tp]) ds t = some a →
      tpFree (countKind .tp pre) a = false →
      ∃ f, dropBVar pre.length t = some f
  | .bvar i, pre, _, a, h, hfr => by
      by_cases h1 : i < pre.length
      · exact ⟨.bvar i, by simp [dropBVar, h1]⟩
      · by_cases h2 : i = pre.length
        · subst h2
          simp only [toTp, lookupBVar_append_eq, beq_self_eq_true, ↓reduceIte,
            Option.map_some, Option.some.injEq] at h
          subst h; simp [tpFree, UNat.toNat_ofNat] at hfr
        · exact ⟨.bvar (i - 1), by simp [dropBVar, h1, h2]⟩
  | .app fn args, pre, ds, a, h, hfr => by
      unfold toTp at h
      split at h
      · exact ⟨_, rfl⟩
      · exact ⟨_, rfl⟩
      · next i =>
          cases hok : isGroundIdx i with
          | false => simp [BasePolicy.baseOk, hok] at h
          | true =>
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length i (locallyClosed_mono (Nat.zero_le _) i hlc0)
              exact ⟨.app "Base" [i], by simp [dropBVar, dropBVarList, hd]⟩
      · next x y =>
          cases hx : toTp .sorted (pre ++ [.tp]) ds x <;>
            cases hy : toTp .sorted (pre ++ [.tp]) ds y <;> simp_all
          subst a
          simp only [tpFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨fx, hfx⟩ := dropBVar_of_toTp_tpFree x pre ds _ hx hfr.1
          obtain ⟨fy, hfy⟩ := dropBVar_of_toTp_tpFree y pre ds _ hy hfr.2
          exact ⟨.app "Arr" [fx, fy], by simp [dropBVar, dropBVarList, hfx, hfy]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp only [tpFree] at hfr
          have hc : countKind .tp (.tp :: pre) = countKind .tp pre + 1 := by simp [countKind]; omega
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTp_tpFree b (.tp :: pre) ds b'
            (by simpa [List.cons_append] using hb') (by rw [hc]; exact hfr)
          exact ⟨.app "Forall" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · cases h
  | .code _, _, _, _, h, _ | .str _, _, _, _, h, _ | .name _, _, _, _, h, _
  | .var _, _, _, _, h, _ | .loc _, _, _, _, h, _ | .fresh _, _, _, _, h, _
  | .lam _, _, _, _, h, _ => by simp [toTp] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem dropBVar_of_toTm_tmFree :
    ∀ (t : TTerm) (pre : List BKind) (ds gs : List Nat) (m : Tm),
      toTm .sorted (pre ++ [.tm]) ds gs t = some m →
      tmFree (countKind .tm pre) m = false →
      ∃ f, dropBVar pre.length t = some f
  | .bvar i, pre, _, _, m, h, hfr => by
      by_cases h1 : i < pre.length
      · exact ⟨.bvar i, by simp [dropBVar, h1]⟩
      · by_cases h2 : i = pre.length
        · subst h2
          simp only [toTm, lookupBVar_append_eq, beq_self_eq_true, ↓reduceIte,
            Option.map_some, Option.some.injEq] at h
          subst h; simp [tmFree, UNat.toNat_ofNat] at hfr
        · exact ⟨.bvar (i - 1), by simp [dropBVar, h1, h2]⟩
  | .app fn args, pre, ds, gs, m, h, hfr => by
      unfold toTm at h
      split at h
      · exact ⟨_, rfl⟩
      · next i =>
          cases hok : isGroundIdx i with
          | false => simp [hok] at h
          | true =>
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length i (locallyClosed_mono (Nat.zero_le _) i hlc0)
              exact ⟨.app "Prim" [i], by simp [dropBVar, dropBVarList, hd]⟩
      · next c =>
          cases hok : isGroundIdx c with
          | false => simp [hok] at h
          | true =>
              have hlc0 : locallyClosed 0 c = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length c (locallyClosed_mono (Nat.zero_le _) c hlc0)
              exact ⟨.app "Named" [c], by simp [dropBVar, dropBVarList, hd]⟩
      · next f0 u =>
          cases hf0 : toTm .sorted (pre ++ [.tm]) ds gs f0 <;>
            cases hu : toTm .sorted (pre ++ [.tm]) ds gs u <;> simp_all
          subst m
          simp only [tmFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmFree f0 pre ds gs _ hf0 hfr.1
          obtain ⟨fu, hfu⟩ := dropBVar_of_toTm_tmFree u pre ds gs _ hu hfr.2
          exact ⟨.app "App" [ff, fu], by simp [dropBVar, dropBVarList, hff, hfu]⟩
      · next a b =>
          cases ha : toTp .sorted (pre ++ [.tm]) ds a <;>
            cases hb : toTm .sorted (.tm :: (pre ++ [.tm])) ds gs b <;> simp_all
          subst m
          simp only [tmFree] at hfr
          have hc : countKind .tm (.tm :: pre) = countKind .tm pre + 1 := by simp [countKind]; omega
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tm a pre ds _ ha
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmFree b (.tm :: pre) ds gs _
            (by simpa [List.cons_append] using hb) (by rw [hc]; exact hfr)
          exact ⟨.app "Lam" [fa, .lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfa, hfb]⟩
      · next p q =>
          cases hp : toTm .sorted (pre ++ [.tm]) ds gs p <;>
            cases hq : toTm .sorted (pre ++ [.tm]) ds gs q <;> simp_all
          subst m
          simp only [tmFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨fp, hfp⟩ := dropBVar_of_toTm_tmFree p pre ds gs _ hp hfr.1
          obtain ⟨fq, hfq⟩ := dropBVar_of_toTm_tmFree q pre ds gs _ hq hfr.2
          exact ⟨.app "Imp" [fp, fq], by simp [dropBVar, dropBVarList, hfp, hfq]⟩
      · next a b =>
          cases ha : toTp .sorted (pre ++ [.tm]) ds a <;>
            cases hb : toTm .sorted (.tm :: (pre ++ [.tm])) ds gs b <;> simp_all
          subst m
          simp only [tmFree] at hfr
          have hc : countKind .tm (.tm :: pre) = countKind .tm pre + 1 := by simp [countKind]; omega
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tm a pre ds _ ha
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmFree b (.tm :: pre) ds gs _
            (by simpa [List.cons_append] using hb) (by rw [hc]; exact hfr)
          exact ⟨.app "All" [fa, .lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfa, hfb]⟩
      · next f0 a =>
          cases hf0 : toTm .sorted (pre ++ [.tm]) ds gs f0 <;>
            cases ha : toTp .sorted (pre ++ [.tm]) ds a <;> simp_all
          subst m
          simp only [tmFree] at hfr
          obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmFree f0 pre ds gs _ hf0 hfr
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tm a pre ds _ ha
          exact ⟨.app "TypeApp" [ff, fa], by simp [dropBVar, dropBVarList, hff, hfa]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp only [tmFree] at hfr
          have hc : countKind .tm (.tp :: pre) = countKind .tm pre := by simp [countKind]
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmFree b (.tp :: pre) ds gs b'
            (by simpa [List.cons_append] using hb') (by rw [hc]; exact hfr)
          exact ⟨.app "TypeLam" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp only [tmFree] at hfr
          have hc : countKind .tm (.tp :: pre) = countKind .tm pre := by simp [countKind]
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmFree b (.tp :: pre) ds gs b'
            (by simpa [List.cons_append] using hb') (by rw [hc]; exact hfr)
          exact ⟨.app "TypeAll" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · cases h
  | .code _, _, _, _, _, h, _ | .str _, _, _, _, _, h, _ | .name _, _, _, _, _, h, _
  | .var _, _, _, _, _, h, _ | .loc _, _, _, _, _, h, _ | .fresh _, _, _, _, _, h, _
  | .lam _, _, _, _, _, h, _ => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

theorem dropBVar_of_toTm_tmTFree :
    ∀ (t : TTerm) (pre : List BKind) (ds gs : List Nat) (m : Tm),
      toTm .sorted (pre ++ [.tp]) ds gs t = some m →
      tmTFree (countKind .tp pre) m = false →
      ∃ f, dropBVar pre.length t = some f
  | .bvar i, pre, _, _, _, h, _ => by
      by_cases h1 : i < pre.length
      · exact ⟨.bvar i, by simp [dropBVar, h1]⟩
      · by_cases h2 : i = pre.length
        · subst h2; simp [toTm, lookupBVar_append_eq] at h
        · exact ⟨.bvar (i - 1), by simp [dropBVar, h1, h2]⟩
  | .app fn args, pre, ds, gs, m, h, hfr => by
      unfold toTm at h
      split at h
      · exact ⟨_, rfl⟩
      · next i =>
          cases hok : isGroundIdx i with
          | false => simp [hok] at h
          | true =>
              have hlc0 : locallyClosed 0 i = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length i (locallyClosed_mono (Nat.zero_le _) i hlc0)
              exact ⟨.app "Prim" [i], by simp [dropBVar, dropBVarList, hd]⟩
      · next c =>
          cases hok : isGroundIdx c with
          | false => simp [hok] at h
          | true =>
              have hlc0 : locallyClosed 0 c = true := by
                simp only [isGroundIdx, Bool.and_eq_true] at hok; exact hok.1.1
              have hd := dropBVar_of_locallyClosed pre.length c (locallyClosed_mono (Nat.zero_le _) c hlc0)
              exact ⟨.app "Named" [c], by simp [dropBVar, dropBVarList, hd]⟩
      · next f0 u =>
          cases hf0 : toTm .sorted (pre ++ [.tp]) ds gs f0 <;>
            cases hu : toTm .sorted (pre ++ [.tp]) ds gs u <;> simp_all
          subst m
          simp only [tmTFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmTFree f0 pre ds gs _ hf0 hfr.1
          obtain ⟨fu, hfu⟩ := dropBVar_of_toTm_tmTFree u pre ds gs _ hu hfr.2
          exact ⟨.app "App" [ff, fu], by simp [dropBVar, dropBVarList, hff, hfu]⟩
      · next a b =>
          cases ha : toTp .sorted (pre ++ [.tp]) ds a <;>
            cases hb : toTm .sorted (.tm :: (pre ++ [.tp])) ds gs b <;> simp_all
          subst m
          simp only [tmTFree, Bool.or_eq_false_iff] at hfr
          have hc : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tpFree a pre ds _ ha hfr.1
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmTFree b (.tm :: pre) ds gs _
            (by simpa [List.cons_append] using hb) (by rw [hc]; exact hfr.2)
          exact ⟨.app "Lam" [fa, .lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfa, hfb]⟩
      · next p q =>
          cases hp : toTm .sorted (pre ++ [.tp]) ds gs p <;>
            cases hq : toTm .sorted (pre ++ [.tp]) ds gs q <;> simp_all
          subst m
          simp only [tmTFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨fp, hfp⟩ := dropBVar_of_toTm_tmTFree p pre ds gs _ hp hfr.1
          obtain ⟨fq, hfq⟩ := dropBVar_of_toTm_tmTFree q pre ds gs _ hq hfr.2
          exact ⟨.app "Imp" [fp, fq], by simp [dropBVar, dropBVarList, hfp, hfq]⟩
      · next a b =>
          cases ha : toTp .sorted (pre ++ [.tp]) ds a <;>
            cases hb : toTm .sorted (.tm :: (pre ++ [.tp])) ds gs b <;> simp_all
          subst m
          simp only [tmTFree, Bool.or_eq_false_iff] at hfr
          have hc : countKind .tp (.tm :: pre) = countKind .tp pre := by simp [countKind]
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tpFree a pre ds _ ha hfr.1
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmTFree b (.tm :: pre) ds gs _
            (by simpa [List.cons_append] using hb) (by rw [hc]; exact hfr.2)
          exact ⟨.app "All" [fa, .lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfa, hfb]⟩
      · next f0 a =>
          cases hf0 : toTm .sorted (pre ++ [.tp]) ds gs f0 <;>
            cases ha : toTp .sorted (pre ++ [.tp]) ds a <;> simp_all
          subst m
          simp only [tmTFree, Bool.or_eq_false_iff] at hfr
          obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmTFree f0 pre ds gs _ hf0 hfr.1
          obtain ⟨fa, hfa⟩ := dropBVar_of_toTp_tpFree a pre ds _ ha hfr.2
          exact ⟨.app "TypeApp" [ff, fa], by simp [dropBVar, dropBVarList, hff, hfa]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp only [tmTFree] at hfr
          have hc : countKind .tp (.tp :: pre) = countKind .tp pre + 1 := by simp [countKind]; omega
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmTFree b (.tp :: pre) ds gs b'
            (by simpa [List.cons_append] using hb') (by rw [hc]; exact hfr)
          exact ⟨.app "TypeLam" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb', rfl⟩ := h
          simp only [tmTFree] at hfr
          have hc : countKind .tp (.tp :: pre) = countKind .tp pre + 1 := by simp [countKind]; omega
          obtain ⟨fb, hfb⟩ := dropBVar_of_toTm_tmTFree b (.tp :: pre) ds gs b'
            (by simpa [List.cons_append] using hb') (by rw [hc]; exact hfr)
          exact ⟨.app "TypeAll" [.lam fb], by simp only [List.length_cons] at hfb; simp [dropBVar, dropBVarList, hfb]⟩
      · cases h
  | .code _, _, _, _, _, h, _ | .str _, _, _, _, _, h, _ | .name _, _, _, _, _, h, _
  | .var _, _, _, _, _, h, _ | .loc _, _, _, _, _, h, _ | .fresh _, _, _, _, _, h, _
  | .lam _, _, _, _, _, h, _ => by simp [toTm] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

private theorem toTm_eq_lam_inv {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}
    {t : TTerm} {a : Tp} {b : Tm} (h : toTm bp bs ds gs t = some (.lam a b)) :
    ∃ A B, t = .app "Lam" [A, .lam B] ∧ toTp bp bs ds A = some a ∧
      toTm bp (.tm :: bs) ds gs B = some b := by
  cases t with
  | app fn args =>
      unfold toTm at h
      split at h
      · simp [Option.map_eq_some_iff] at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next f0 u0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTm bp bs ds gs u0 <;> simp [h1, h2] at h
      · next a0 b0 =>
          cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
          exact ⟨a0, b0, rfl, h.1 ▸ h1, h.2 ▸ h2⟩
      · next p0 q0 => cases h1 : toTm bp bs ds gs p0 <;> cases h2 : toTm bp bs ds gs q0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next f0 a0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTp bp bs ds a0 <;> simp [h1, h2] at h
      · simp [Option.map_eq_some_iff] at h
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | bvar _ => simp [toTm, Option.map_eq_some_iff] at h
  | _ => simp [toTm] at h

private theorem toTm_eq_typeLam_inv {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}
    {t : TTerm} {b : Tm} (h : toTm bp bs ds gs t = some (.typeLam b)) :
    ∃ B, t = .app "TypeLam" [.lam B] ∧ toTm bp (.tp :: bs) ds gs B = some b := by
  cases t with
  | app fn args =>
      unfold toTm at h
      split at h
      · simp [Option.map_eq_some_iff] at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next f0 u0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTm bp bs ds gs u0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next p0 q0 => cases h1 : toTm bp bs ds gs p0 <;> cases h2 : toTm bp bs ds gs q0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next f0 a0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTp bp bs ds a0 <;> simp [h1, h2] at h
      · next b0 =>
          simp only [Option.map_eq_some_iff, Tm.typeLam.injEq] at h
          obtain ⟨b', hb', rfl⟩ := h; exact ⟨b0, rfl, hb'⟩
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | bvar _ => simp [toTm, Option.map_eq_some_iff] at h
  | _ => simp [toTm] at h

private theorem toTm_eq_app_inv {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}
    {t : TTerm} {f x : Tm} (h : toTm bp bs ds gs t = some (.app f x)) :
    ∃ F X, t = .app "App" [F, X] ∧ toTm bp bs ds gs F = some f ∧ toTm bp bs ds gs X = some x := by
  cases t with
  | app fn args =>
      unfold toTm at h
      split at h
      · simp [Option.map_eq_some_iff] at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next f0 u0 =>
          cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTm bp bs ds gs u0 <;> simp [h1, h2] at h
          exact ⟨f0, u0, rfl, h.1 ▸ h1, h.2 ▸ h2⟩
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next p0 q0 => cases h1 : toTm bp bs ds gs p0 <;> cases h2 : toTm bp bs ds gs q0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next f0 a0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTp bp bs ds a0 <;> simp [h1, h2] at h
      · simp [Option.map_eq_some_iff] at h
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | bvar _ => simp [toTm, Option.map_eq_some_iff] at h
  | _ => simp [toTm] at h

private theorem toTm_eq_typeApp_inv {bp : BasePolicy} {bs : List BKind} {ds gs : List Nat}
    {t : TTerm} {f : Tm} {a : Tp} (h : toTm bp bs ds gs t = some (.typeApp f a)) :
    ∃ F A, t = .app "TypeApp" [F, A] ∧ toTm bp bs ds gs F = some f ∧ toTp bp bs ds A = some a := by
  cases t with
  | app fn args =>
      unfold toTm at h
      split at h
      · simp [Option.map_eq_some_iff] at h
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next f0 u0 => cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTm bp bs ds gs u0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next p0 q0 => cases h1 : toTm bp bs ds gs p0 <;> cases h2 : toTm bp bs ds gs q0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp bs ds a0 <;> cases h2 : toTm bp (.tm :: bs) ds gs b0 <;> simp [h1, h2] at h
      · next f0 a0 =>
          cases h1 : toTm bp bs ds gs f0 <;> cases h2 : toTp bp bs ds a0 <;> simp [h1, h2] at h
          exact ⟨f0, a0, rfl, h.1 ▸ h1, h.2 ▸ h2⟩
      · simp [Option.map_eq_some_iff] at h
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | bvar _ => simp [toTm, Option.map_eq_some_iff] at h
  | _ => simp [toTm] at h

private theorem toTm_eq_db_z_inv {bp : BasePolicy} {ds gs : List Nat} {t : TTerm}
    (h : toTm bp [.tm] ds gs t = some (.db .z)) : t = .bvar 0 := by
  cases t with
  | bvar j =>
      cases j with
      | zero => rfl
      | succ _ => simp [toTm, lookupBVar] at h
  | app fn args =>
      unfold toTm at h
      split at h
      · simp only [Option.map_eq_some_iff, Tm.db.injEq] at h
        obtain ⟨p, _, hp⟩ := h
        have := congrArg UNat.toNat hp
        simp [countKind, UNat.toNat_ofNat, UNat.toNat] at this
      · split at h <;> simp at h
      · split at h <;> simp at h
      · next f0 u0 => cases h1 : toTm bp [.tm] ds gs f0 <;> cases h2 : toTm bp [.tm] ds gs u0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp [.tm] ds a0 <;> cases h2 : toTm bp [.tm, .tm] ds gs b0 <;> simp [h1, h2] at h
      · next p0 q0 => cases h1 : toTm bp [.tm] ds gs p0 <;> cases h2 : toTm bp [.tm] ds gs q0 <;> simp [h1, h2] at h
      · next a0 b0 => cases h1 : toTp bp [.tm] ds a0 <;> cases h2 : toTm bp [.tm, .tm] ds gs b0 <;> simp [h1, h2] at h
      · next f0 a0 => cases h1 : toTm bp [.tm] ds gs f0 <;> cases h2 : toTp bp [.tm] ds a0 <;> simp [h1, h2] at h
      · simp [Option.map_eq_some_iff] at h
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | _ => simp [toTm] at h

private theorem toTp_eq_var_z_inv {bp : BasePolicy} {ds : List Nat} {t : TTerm}
    (h : toTp bp [.tp] ds t = some (.var .z)) : t = .bvar 0 := by
  cases t with
  | bvar j =>
      cases j with
      | zero => rfl
      | succ _ => simp [toTp, lookupBVar] at h
  | app fn args =>
      unfold toTp at h
      split at h
      · simp only [Option.map_eq_some_iff, Tp.var.injEq] at h
        obtain ⟨p, _, hp⟩ := h
        have := congrArg UNat.toNat hp
        simp [countKind, UNat.toNat_ofNat, UNat.toNat] at this
      · cases h
      · split at h <;> simp at h
      · next x0 y0 => cases h1 : toTp bp [.tp] ds x0 <;> cases h2 : toTp bp [.tp] ds y0 <;> simp [h1, h2] at h
      · simp [Option.map_eq_some_iff] at h
      · cases h
  | _ => simp [toTp] at h

/-- Under universal-wildcard disequation semantics (`TermIsNf`), every sorted `is-nf`
    term translates to a beta-eta normal form (`TmNf m m`). -/
theorem termIsNf_to_tmNf {t : TTerm} (hnf : TermIsNf t) :
    ∀ {ds gs : List Nat} {m : Tm}, toTm .sorted [] ds gs t = some m → TmNf m m := by
  induction hnf with
  | var x =>
      intro ds gs m h
      by_cases hlv : ∃ k, x = .app "lv" [.name k]
      · obtain ⟨k, rfl⟩ := hlv
        simp only [toTm, Option.map_eq_some_iff] at h
        obtain ⟨_, _, rfl⟩ := h; exact .db
      · rw [toTm_fv_none _ _ _ _ _ (fun k hk => hlv ⟨k, hk⟩)] at h; cases h
  | prim i =>
      intro ds gs m h
      simp only [toTm] at h
      split at h
      · cases h; exact .prim
      · cases h
  | const c =>
      intro ds gs m h
      simp only [toTm] at h
      split at h
      · cases h; exact .named
      · cases h
  | @app f u hno _ _ ihf ihu =>
      intro ds gs m h
      simp only [toTm] at h
      cases hf : toTm .sorted [] ds gs f with
      | none => simp [hf] at h
      | some f' =>
          cases hu : toTm .sorted [] ds gs u with
          | none => simp [hf, hu] at h
          | some u' =>
              simp only [hf, hu, Option.some.injEq] at h; subst h
              refine .app (ihf hf) (ihu hu) ?_
              cases f' with
              | db _ => exact .db
              | named _ => exact .named
              | prim _ => exact .prim
              | app _ _ => exact .app
              | imp _ _ => exact .imp
              | all _ _ => exact .all
              | typeApp _ _ => exact .typeApp
              | typeLam _ => exact .typeLam
              | typeAll _ => exact .typeAll
              | lam _ _ =>
                  obtain ⟨A0, B0, rfl, _, _⟩ := toTm_eq_lam_inv hf
                  exact absurd rfl (hno A0 (.lam B0))
  | @tapp f A hno _ ihf =>
      intro ds gs m h
      simp only [toTm] at h
      cases hf : toTm .sorted [] ds gs f with
      | none => simp [hf] at h
      | some f' =>
          cases ha : toTp .sorted [] ds A with
          | none => simp [hf, ha] at h
          | some a' =>
              simp only [hf, ha, Option.some.injEq] at h; subst h
              refine .typeApp (ihf hf) ?_
              cases f' with
              | db _ => exact .db
              | named _ => exact .named
              | prim _ => exact .prim
              | app _ _ => exact .app
              | lam _ _ => exact .lam
              | imp _ _ => exact .imp
              | all _ _ => exact .all
              | typeApp _ _ => exact .typeApp
              | typeAll _ => exact .typeAll
              | typeLam _ =>
                  obtain ⟨B0, rfl, _⟩ := toTm_eq_typeLam_inv hf
                  exact absurd rfl (hno (.lam B0))
  | @imp p q _ _ ihp ihq =>
      intro ds gs m h
      simp only [toTm] at h
      cases hp : toTm .sorted [] ds gs p with
      | none => simp [hp] at h
      | some p' =>
          cases hq : toTm .sorted [] ds gs q with
          | none => simp [hp, hq] at h
          | some q' =>
              simp only [hp, hq, Option.some.injEq] at h; subst h
              exact .imp (ihp hp) (ihq hq)
  | @all A b L hlc _ ihb =>
      intro ds gs m h
      simp only [toTm] at h
      cases ha : toTp .sorted [] ds A with
      | none => simp [ha] at h
      | some a' =>
          cases hb : toTm .sorted [.tm] ds gs b with
          | none => simp [ha, hb] at h
          | some b' =>
              simp only [ha, hb, Option.some.injEq] at h; subst h
              let k := freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
              have hna := not_mem_freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
              have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
              have hkb : k ∉ namesOf b := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
              have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
              have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
              have ho := toTm_open .sorted b .tm [] ds gs k hlc hkb hkd hkg
              simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
                show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
              exact .all (ihb k hkL (ho.trans hb))
  | @tall b L hlc _ ihb =>
      intro ds gs m h
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      let k := freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
      have hna := not_mem_freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
      have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
      have hkb : k ∉ namesOf b := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
      have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
      have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
      have ho := toTm_open .sorted b .tp [] ds gs k hlc hkb hkd hkg
      simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
        show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at ho
      exact .typeAll (ihb k hkL (ho.trans hb))
  | @lam A b hnoeta L hlc _ ihb =>
      intro ds gs m h
      simp only [toTm] at h
      cases ha : toTp .sorted [] ds A with
      | none => simp [ha] at h
      | some a' =>
          cases hb : toTm .sorted [.tm] ds gs b with
          | none => simp [ha, hb] at h
          | some b' =>
              simp only [ha, hb, Option.some.injEq] at h; subst h
              let k := freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
              have hna := not_mem_freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
              have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
              have hkb : k ∉ namesOf b := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
              have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
              have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
              have ho := toTm_open .sorted b .tm [] ds gs k hlc hkb hkd hkg
              simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
                show (BKind.tm == .tp) = false from rfl, Bool.false_eq_true] at ho
              refine .lam (ihb k hkL (ho.trans hb)) ?_
              cases b' with
              | db _ => exact .db
              | named _ => exact .named
              | prim _ => exact .prim
              | lam _ _ => exact .lam
              | imp _ _ => exact .imp
              | all _ _ => exact .all
              | typeApp _ _ => exact .typeApp
              | typeLam _ => exact .typeLam
              | typeAll _ => exact .typeAll
              | app f' x' =>
                  refine .app ?_
                  cases x' with
                  | named _ => exact .noNamed
                  | prim _ => exact .noPrim
                  | app _ _ => exact .noApp
                  | lam _ _ => exact .noLam
                  | imp _ _ => exact .noImp
                  | all _ _ => exact .noAll
                  | typeApp _ _ => exact .noTApp
                  | typeLam _ => exact .noTLam
                  | typeAll _ => exact .noTAll
                  | db j =>
                      cases j with
                      | s _ => exact .noDb
                      | z =>
                          cases hfr : tmFree 0 f' with
                          | true =>
                              exact .etaFree (tmFree_iff.mpr (by simp [UNat.toNat, hfr, ofBool]))
                          | false =>
                              exfalso
                              obtain ⟨f0, x0, rfl, hf0, hx0⟩ := toTm_eq_app_inv hb
                              have hx0_eq := toTm_eq_db_z_inv hx0
                              subst hx0_eq
                              simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                              obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmFree f0 [] ds gs f'
                                (by simpa using hf0) (by simpa [countKind] using hfr)
                              obtain ⟨hr, hlcf⟩ := dropBVar_spec 0 f0 ff hff
                              have hr' : hoRen Nat.succ ff = f0 := by
                                rw [← hr]; exact hoRen_congr (fun i => by simp [liftAt]) ff
                              exact hnoeta ff (hlcf hlc.1) (by rw [hr'])
  | @tlam b hnoeta L hlc _ ihb =>
      intro ds gs m h
      simp only [toTm, Option.map_eq_some_iff] at h
      obtain ⟨b', hb, rfl⟩ := h
      let k := freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
      have hna := not_mem_freshAbove 0 (L ++ namesOf b ++ ds ++ gs)
      have hkL : k ∉ L := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
      have hkb : k ∉ namesOf b := fun hm => hna (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hm)))
      have hkd : k ∉ ds := fun hm => hna (List.mem_append_left _ (List.mem_append_right _ hm))
      have hkg : k ∉ gs := fun hm => hna (List.mem_append_right _ hm)
      have ho := toTm_open .sorted b .tp [] ds gs k hlc hkb hkd hkg
      simp only [List.nil_append, beq_self_eq_true, ↓reduceIte,
        show (BKind.tp == .tm) = false from rfl, Bool.false_eq_true] at ho
      refine .typeLam (ihb k hkL (ho.trans hb)) ?_
      cases b' with
      | db _ => exact .db
      | named _ => exact .named
      | prim _ => exact .prim
      | app _ _ => exact .app
      | lam _ _ => exact .lam
      | imp _ _ => exact .imp
      | all _ _ => exact .all
      | typeLam _ => exact .typeLam
      | typeAll _ => exact .typeAll
      | typeApp f' a' =>
          refine .typeApp ?_
          cases a' with
          | prop => exact .noProp
          | base _ => exact .noBase
          | arr _ _ => exact .noArr
          | all _ => exact .noAll
          | var j =>
              cases j with
              | s _ => exact .noVar
              | z =>
                  cases hfr : tmTFree 0 f' with
                  | true =>
                      exact .tetaFree (tmTFree_iff.mpr (by simp [UNat.toNat, hfr, ofBool]))
                  | false =>
                      exfalso
                      obtain ⟨f0, a0, rfl, hf0, ha0⟩ := toTm_eq_typeApp_inv hb
                      have ha0_eq := toTp_eq_var_z_inv ha0
                      subst ha0_eq
                      simp only [locallyClosed, locallyClosedList, Bool.and_eq_true, and_true] at hlc
                      obtain ⟨ff, hff⟩ := dropBVar_of_toTm_tmTFree f0 [] ds gs f'
                        (by simpa using hf0) (by simpa [countKind] using hfr)
                      obtain ⟨hr, hlcf⟩ := dropBVar_spec 0 f0 ff hff
                      have hr' : hoRen Nat.succ ff = f0 := by
                        rw [← hr]; exact hoRen_congr (fun i => by simp [liftAt]) ff
                      exact hnoeta ff (hlcf hlc.1) (by rw [hr'])

/-! ## Part 7b: Transitive axiom & hole support closure (9 forward rules) -/

/-- State of the 9 Part 7b support-tracking forward rules (`use/*`, `dep/ax`, `dep/hole`). -/
structure SupportState where
  pfCollect : TTerm → TTerm → Prop
  pfUses : TTerm → TTerm → Prop
  knownDepAx : TTerm → TTerm → Prop
  knownDepHole : TTerm → TTerm → Prop

/-- One firing of any of the 9 Part 7b `(transform ...)` entries in `MegalodonKernel.tcalc`. -/
inductive SupportStep : SupportState → SupportState → Prop where
  | useKnown {s : SupportState} {t k : TTerm}
      (hr : s.pfCollect t (.app "Known" [k])) :
      SupportStep s { s with pfUses := fun t' k' => s.pfUses t' k' ∨ (t' = t ∧ k' = k) }
  | useTmap {s : SupportState} {t d u : TTerm}
      (hr : s.pfCollect t (.app "TermApp" [d, u])) :
      SupportStep s { s with pfCollect := fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = d) }
  | usePfap {s : SupportState} {t d e : TTerm}
      (hr : s.pfCollect t (.app "ProofApp" [d, e])) :
      SupportStep s { s with pfCollect := (fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = d) ∨ (t' = t ∧ d' = e)) }
  | useTpap {s : SupportState} {t d A : TTerm}
      (hr : s.pfCollect t (.app "PfTypeApp" [d, A])) :
      SupportStep s { s with pfCollect := fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = d) }
  | usePlam {s : SupportState} {t P body : TTerm}
      (hr : s.pfCollect t (.app "ProofLam" [P, .lam body])) :
      SupportStep s { s with pfCollect := (fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = hoSubst (hoInstMap 0 (.app "fv" [.app "dep" []])) body)) }
  | useMlam {s : SupportState} {t A body : TTerm}
      (hr : s.pfCollect t (.app "TermLam" [A, .lam body])) :
      SupportStep s { s with pfCollect := (fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = hoSubst (hoInstMap 0 (.app "fv" [.app "dep" []])) body)) }
  | useTlam {s : SupportState} {t body : TTerm}
      (hr : s.pfCollect t (.app "PfTypeLam" [.lam body])) :
      SupportStep s { s with pfCollect := (fun t' d' => s.pfCollect t' d' ∨ (t' = t ∧ d' = hoSubst (hoInstMap 0 (.app "fv" [.app "dep" []])) body)) }
  | depAx {s : SupportState} {t k ax : TTerm}
      (hu : s.pfUses t k) (hk : s.knownDepAx k ax) :
      SupportStep s { s with knownDepAx := fun t' a' => s.knownDepAx t' a' ∨ (t' = t ∧ a' = ax) }
  | depHole {s : SupportState} {t k h : TTerm}
      (hu : s.pfUses t k) (hk : s.knownDepHole k h) :
      SupportStep s { s with knownDepHole := fun t' h' => s.knownDepHole t' h' ∨ (t' = t ∧ h' = h) }

/-- Direct syntactic `Known` citation occurring anywhere in a proof term, tracking any
    replacement of `.bvar` positions by `(fv dep)` as done by `use/plam`, `use/mlam`, `use/tlam`. -/
def rawPfKnowns (t : TTerm) (k : TTerm) : Prop :=
  match t with
  | .app "Known" [c] => c = k ∧ ∀ d, hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) c = c
  | .app "TermApp" [d, _] => rawPfKnowns d k
  | .app "ProofApp" [d, e] => rawPfKnowns d k ∨ rawPfKnowns e k
  | .app "PfTypeApp" [d, _] => rawPfKnowns d k
  | .app "ProofLam" [_, .lam b] => rawPfKnowns b k
  | .app "TermLam" [_, .lam b] => rawPfKnowns b k
  | .app "PfTypeLam" [.lam b] => rawPfKnowns b k
  | _ => False

/-- A proof term is well-scoped for support scanning when every `Known c` argument is locally
    closed (true of every term accepted by `toPf`). -/
def rawPfClosedKnowns : TTerm → Prop
  | .app "Known" [c] => locallyClosed 0 c = true
  | .app "TermApp" [d, _] => rawPfClosedKnowns d
  | .app "ProofApp" [d, e] => rawPfClosedKnowns d ∧ rawPfClosedKnowns e
  | .app "PfTypeApp" [d, _] => rawPfClosedKnowns d
  | .app "ProofLam" [_, .lam b] => rawPfClosedKnowns b
  | .app "TermLam" [_, .lam b] => rawPfClosedKnowns b
  | .app "PfTypeLam" [.lam b] => rawPfClosedKnowns b
  | _ => True

private theorem rawPfClosedKnowns_other (f : String) (args : List TTerm)
    (h1 : f ≠ "Known") (h2 : f ≠ "TermApp") (h3 : f ≠ "ProofApp") (h4 : f ≠ "PfTypeApp")
    (h5 : f ≠ "ProofLam") (h6 : f ≠ "TermLam") (h7 : f ≠ "PfTypeLam") :
    rawPfClosedKnowns (.app f args) := by
  unfold rawPfClosedKnowns; split <;> first | trivial | (exfalso; simp_all)

private theorem rawPfKnowns_other (f : String) (args : List TTerm) (k : TTerm)
    (h1 : f ≠ "Known") (h2 : f ≠ "TermApp") (h3 : f ≠ "ProofApp") (h4 : f ≠ "PfTypeApp")
    (h5 : f ≠ "ProofLam") (h6 : f ≠ "TermLam") (h7 : f ≠ "PfTypeLam") :
    ¬ rawPfKnowns (.app f args) k := by
  unfold rawPfKnowns; split <;> first | (intro h; exact h) | (exfalso; simp_all)

private theorem dep_lc : locallyClosed 0 (.app "fv" [.app "dep" []]) = true := rfl

private theorem hoSubst_dep_not_lam (d : Nat) (x b' : TTerm)
    (h : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x = .lam b') :
    ∃ b, x = .lam b ∧ b' = hoSubst (hoInstMap (d + 1) (.app "fv" [.app "dep" []])) b := by
  cases x with
  | bvar i =>
      simp only [hoSubst, hoInstMap] at h
      split at h
      · cases h
      · split at h <;> cases h
  | lam b =>
      rw [hoSubst_lam_hoInstMap dep_lc] at h
      injection h with hb
      exact ⟨b, rfl, hb.symm⟩
  | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ =>
      simp [hoSubst] at h

private theorem rawPfClosedKnowns_subst_dep : ∀ (d : Nat) (t : TTerm),
    rawPfClosedKnowns t →
    rawPfClosedKnowns (hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) t)
  | d, .bvar i, _ => by
      simp only [hoSubst, hoInstMap]
      split
      · trivial
      · split <;> trivial
  | d, .app f args, ht => by
      simp only [hoSubst]
      by_cases h1 : f = "Known"
      · subst h1; cases args with
        | cons c rest => cases rest with
          | nil =>
              simp only [rawPfClosedKnowns] at ht
              simp only [hoSubstList, hoSubst_closed0 ht, rawPfClosedKnowns, ht]
          | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
        | nil => simp [hoSubstList, rawPfClosedKnowns]
      · by_cases h2 : f = "TermApp"
        · subst h2; cases args with
          | cons p rest => cases rest with
            | cons _ rest2 => cases rest2 with
              | nil => exact rawPfClosedKnowns_subst_dep d p ht
              | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
            | nil => simp [hoSubstList, rawPfClosedKnowns]
          | nil => simp [hoSubstList, rawPfClosedKnowns]
        · by_cases h3 : f = "ProofApp"
          · subst h3; cases args with
            | cons p rest => cases rest with
              | cons q rest2 => cases rest2 with
                | nil => exact ⟨rawPfClosedKnowns_subst_dep d p ht.1, rawPfClosedKnowns_subst_dep d q ht.2⟩
                | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
              | nil => simp [hoSubstList, rawPfClosedKnowns]
            | nil => simp [hoSubstList, rawPfClosedKnowns]
          · by_cases h4 : f = "PfTypeApp"
            · subst h4; cases args with
              | cons p rest => cases rest with
                | cons _ rest2 => cases rest2 with
                  | nil => exact rawPfClosedKnowns_subst_dep d p ht
                  | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
                | nil => simp [hoSubstList, rawPfClosedKnowns]
              | nil => simp [hoSubstList, rawPfClosedKnowns]
            · by_cases h5 : f = "ProofLam"
              · subst h5; cases args with
                | cons _ rest => cases rest with
                  | cons x rest2 => cases rest2 with
                    | nil =>
                        simp only [hoSubstList]
                        cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                        | lam b' =>
                            obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                            exact rawPfClosedKnowns_subst_dep (d + 1) b ht
                        | _ => simp [rawPfClosedKnowns]
                    | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
                  | nil => simp [hoSubstList, rawPfClosedKnowns]
                | nil => simp [hoSubstList, rawPfClosedKnowns]
              · by_cases h6 : f = "TermLam"
                · subst h6; cases args with
                  | cons _ rest => cases rest with
                    | cons x rest2 => cases rest2 with
                      | nil =>
                          simp only [hoSubstList]
                          cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                          | lam b' =>
                              obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                              exact rawPfClosedKnowns_subst_dep (d + 1) b ht
                          | _ => simp [rawPfClosedKnowns]
                      | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
                    | nil => simp [hoSubstList, rawPfClosedKnowns]
                  | nil => simp [hoSubstList, rawPfClosedKnowns]
                · by_cases h7 : f = "PfTypeLam"
                  · subst h7; cases args with
                    | cons x rest => cases rest with
                      | nil =>
                          simp only [hoSubstList]
                          cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                          | lam b' =>
                              obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                              exact rawPfClosedKnowns_subst_dep (d + 1) b ht
                          | _ => simp [rawPfClosedKnowns]
                      | cons _ _ => simp [hoSubstList, rawPfClosedKnowns]
                    | nil => simp [hoSubstList, rawPfClosedKnowns]
                  · exact rawPfClosedKnowns_other f _ h1 h2 h3 h4 h5 h6 h7
  | _, .code _, _ | _, .str _, _ | _, .name _, _
  | _, .var _, _ | _, .loc _, _ | _, .fresh _, _ | _, .lam _, _ => trivial
termination_by _ t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

private theorem rawPfKnowns_subst_dep (k : TTerm) : ∀ (d : Nat) (t : TTerm),
    rawPfClosedKnowns t →
    rawPfKnowns (hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) t) k →
    rawPfKnowns t k
  | d, .bvar i, _, h => by
      simp only [hoSubst, hoInstMap] at h
      split at h
      · exact h
      · split at h <;> exact h
  | d, .app f args, ht, h => by
      simp only [hoSubst] at h
      by_cases h1 : f = "Known"
      · subst h1; cases args with
        | cons c rest => cases rest with
          | nil =>
              simp only [rawPfClosedKnowns] at ht
              simp only [hoSubstList, hoSubst_closed0 ht, rawPfKnowns] at h ⊢
              exact h
          | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
        | nil => simp [hoSubstList, rawPfKnowns] at h
      · by_cases h2 : f = "TermApp"
        · subst h2; cases args with
          | cons p rest => cases rest with
            | cons _ rest2 => cases rest2 with
              | nil => exact rawPfKnowns_subst_dep k d p ht h
              | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
            | nil => simp [hoSubstList, rawPfKnowns] at h
          | nil => simp [hoSubstList, rawPfKnowns] at h
        · by_cases h3 : f = "ProofApp"
          · subst h3; cases args with
            | cons p rest => cases rest with
              | cons q rest2 => cases rest2 with
                | nil =>
                    exact h.elim (fun h1 => Or.inl (rawPfKnowns_subst_dep k d p ht.1 h1))
                                 (fun h2 => Or.inr (rawPfKnowns_subst_dep k d q ht.2 h2))
                | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
              | nil => simp [hoSubstList, rawPfKnowns] at h
            | nil => simp [hoSubstList, rawPfKnowns] at h
          · by_cases h4 : f = "PfTypeApp"
            · subst h4; cases args with
              | cons p rest => cases rest with
                | cons _ rest2 => cases rest2 with
                  | nil => exact rawPfKnowns_subst_dep k d p ht h
                  | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
                | nil => simp [hoSubstList, rawPfKnowns] at h
              | nil => simp [hoSubstList, rawPfKnowns] at h
            · by_cases h5 : f = "ProofLam"
              · subst h5; cases args with
                | cons _ rest => cases rest with
                  | cons x rest2 => cases rest2 with
                    | nil =>
                        simp only [hoSubstList] at h
                        cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                        | lam b' =>
                            rw [hx] at h
                            obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                            exact rawPfKnowns_subst_dep k (d + 1) b ht h
                        | _ => rw [hx] at h; simp [rawPfKnowns] at h
                    | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
                  | nil => simp [hoSubstList, rawPfKnowns] at h
                | nil => simp [hoSubstList, rawPfKnowns] at h
              · by_cases h6 : f = "TermLam"
                · subst h6; cases args with
                  | cons _ rest => cases rest with
                    | cons x rest2 => cases rest2 with
                      | nil =>
                          simp only [hoSubstList] at h
                          cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                          | lam b' =>
                              rw [hx] at h
                              obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                              exact rawPfKnowns_subst_dep k (d + 1) b ht h
                          | _ => rw [hx] at h; simp [rawPfKnowns] at h
                      | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
                    | nil => simp [hoSubstList, rawPfKnowns] at h
                  | nil => simp [hoSubstList, rawPfKnowns] at h
                · by_cases h7 : f = "PfTypeLam"
                  · subst h7; cases args with
                    | cons x rest => cases rest with
                      | nil =>
                          simp only [hoSubstList] at h
                          cases hx : hoSubst (hoInstMap d (.app "fv" [.app "dep" []])) x with
                          | lam b' =>
                              rw [hx] at h
                              obtain ⟨b, rfl, rfl⟩ := hoSubst_dep_not_lam d x b' hx
                              exact rawPfKnowns_subst_dep k (d + 1) b ht h
                          | _ => rw [hx] at h; simp [rawPfKnowns] at h
                      | cons _ _ => simp [hoSubstList, rawPfKnowns] at h
                    | nil => simp [hoSubstList, rawPfKnowns] at h
                  · exact False.elim (rawPfKnowns_other f _ k h1 h2 h3 h4 h5 h6 h7 h)
  | _, .code _, _, h | _, .str _, _, h | _, .name _, _, h
  | _, .var _, _, h | _, .loc _, _, h | _, .fresh _, _, h | _, .lam _, _, h => h
termination_by _ t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- Every proof term accepted by `toPf` has closed `Known` payloads. -/
theorem rawPfClosedKnowns_of_toPf (bp : BasePolicy) :
    ∀ (t : TTerm) (bs : List BKind) (ds gs hs : List Nat) (p : Pf),
      toPf bp bs ds gs hs t = some p → rawPfClosedKnowns t
  | .app fn args, bs, ds, gs, hs, p, h => by
      unfold toPf at h
      split at h
      · trivial
      · trivial
      · next c =>
          split at h
          · next hg => simp only [isGroundIdx, Bool.and_eq_true] at hg; exact hg.1.1
          · cases h
      · next d u =>
          cases hd : toPf bp bs ds gs hs d <;> cases hu : toTm bp bs ds gs u <;> simp_all
          exact rawPfClosedKnowns_of_toPf bp d bs ds gs hs _ hd
      · next d e =>
          cases hd : toPf bp bs ds gs hs d <;> cases he : toPf bp bs ds gs hs e <;> simp_all
          exact ⟨rawPfClosedKnowns_of_toPf bp d bs ds gs hs _ hd,
                 rawPfClosedKnowns_of_toPf bp e bs ds gs hs _ he⟩
      · next q b =>
          cases hq : toTm bp bs ds gs q <;> cases hb : toPf bp (.pf :: bs) ds gs hs b <;> simp_all
          exact rawPfClosedKnowns_of_toPf bp b (.pf :: bs) ds gs hs _ hb
      · next a b =>
          cases ha : toTp bp bs ds a <;> cases hb : toPf bp (.tm :: bs) ds gs hs b <;> simp_all
          exact rawPfClosedKnowns_of_toPf bp b (.tm :: bs) ds gs hs _ hb
      · next d a =>
          cases hd : toPf bp bs ds gs hs d <;> cases ha : toTp bp bs ds a <;> simp_all
          exact rawPfClosedKnowns_of_toPf bp d bs ds gs hs _ hd
      · next b =>
          simp only [Option.map_eq_some_iff] at h
          obtain ⟨b', hb, _⟩ := h
          exact rawPfClosedKnowns_of_toPf bp b (.tp :: bs) ds gs hs b' hb
      · cases h
  | .bvar _, _, _, _, _, _, h | .code _, _, _, _, _, _, h | .str _, _, _, _, _, _, h
  | .name _, _, _, _, _, _, h | .var _, _, _, _, _, _, h | .loc _, _, _, _, _, _, h
  | .fresh _, _, _, _, _, _, h | .lam _, _, _, _, _, _, h => by simp [toPf] at h
termination_by t => termDepth t
decreasing_by all_goals (subst_vars; simp only [termDepth, termDepthList]; omega)

/-- Invariant preserved by every firing of the 9 Part 7b forward rules: `knownDepAx` and
    `knownDepHole` stay contained in transitive reachability along `edge` into `isAx` / `isHole`. -/
structure SupportSound (edge : TTerm → TTerm → Prop) (isAx isHole : TTerm → Prop)
    (s : SupportState) : Prop where
  collect_closed : ∀ t d, s.pfCollect t d → rawPfClosedKnowns d
  collect_sub : ∀ t d k, s.pfCollect t d → rawPfKnowns d k → edge t k
  uses_sub : ∀ t k, s.pfUses t k → edge t k
  ax_sub : ∀ t ax, s.knownDepAx t ax → Relation.ReflTransGen edge t ax ∧ isAx ax
  hole_sub : ∀ t h, s.knownDepHole t h → Relation.ReflTransGen edge t h ∧ isHole h

theorem supportStep_preserves_sound {edge : TTerm → TTerm → Prop} {isAx isHole : TTerm → Prop}
    {s₁ s₂ : SupportState} (hs : SupportSound edge isAx isHole s₁) (hstep : SupportStep s₁ s₂) :
    SupportSound edge isAx isHole s₂ := by
  cases hstep with
  | @useKnown t k hr =>
      refine ⟨hs.collect_closed, hs.collect_sub, fun t' k' h => ?_, hs.ax_sub, hs.hole_sub⟩
      rcases h with h | ⟨ht, hk⟩
      · exact hs.uses_sub _ _ h
      · rw [ht, hk]
        have hcl : locallyClosed 0 k = true := hs.collect_closed _ _ hr
        exact hs.collect_sub _ _ _ hr ⟨rfl, fun d => hoSubst_closed0 hcl⟩
  | @useTmap t d u hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]; exact hs.collect_closed t (.app "TermApp" [d, u]) hr
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [ht]; rw [hd] at hk; exact hs.collect_sub t (.app "TermApp" [d, u]) k hr hk
  | @usePfap t d e hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩ | ⟨ht, he⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]; exact (hs.collect_closed t (.app "ProofApp" [d, e]) hr).1
        · rw [he]; exact (hs.collect_closed t (.app "ProofApp" [d, e]) hr).2
      · rcases h with h | ⟨ht, hd⟩ | ⟨ht, he⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [ht]; rw [hd] at hk; exact hs.collect_sub t (.app "ProofApp" [d, e]) k hr (Or.inl hk)
        · rw [ht]; rw [he] at hk; exact hs.collect_sub t (.app "ProofApp" [d, e]) k hr (Or.inr hk)
  | @useTpap t d A hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]; exact hs.collect_closed t (.app "PfTypeApp" [d, A]) hr
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [ht]; rw [hd] at hk; exact hs.collect_sub t (.app "PfTypeApp" [d, A]) k hr hk
  | @usePlam t P body hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]
          exact rawPfClosedKnowns_subst_dep 0 body (hs.collect_closed t (.app "ProofLam" [P, .lam body]) hr)
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [hd] at hk; rw [ht]
          exact hs.collect_sub t (.app "ProofLam" [P, .lam body]) k hr
            (rawPfKnowns_subst_dep k 0 body (hs.collect_closed t (.app "ProofLam" [P, .lam body]) hr) hk)
  | @useMlam t A body hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]
          exact rawPfClosedKnowns_subst_dep 0 body (hs.collect_closed t (.app "TermLam" [A, .lam body]) hr)
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [hd] at hk; rw [ht]
          exact hs.collect_sub t (.app "TermLam" [A, .lam body]) k hr
            (rawPfKnowns_subst_dep k 0 body (hs.collect_closed t (.app "TermLam" [A, .lam body]) hr) hk)
  | @useTlam t body hr =>
      refine ⟨fun t' d' h => ?_, fun t' d' k h hk => ?_, hs.uses_sub, hs.ax_sub, hs.hole_sub⟩
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_closed _ _ h
        · rw [hd]
          exact rawPfClosedKnowns_subst_dep 0 body (hs.collect_closed t (.app "PfTypeLam" [.lam body]) hr)
      · rcases h with h | ⟨ht, hd⟩
        · exact hs.collect_sub _ _ _ h hk
        · rw [hd] at hk; rw [ht]
          exact hs.collect_sub t (.app "PfTypeLam" [.lam body]) k hr
            (rawPfKnowns_subst_dep k 0 body (hs.collect_closed t (.app "PfTypeLam" [.lam body]) hr) hk)
  | @depAx t k ax hu hk =>
      refine ⟨hs.collect_closed, hs.collect_sub, hs.uses_sub, fun t' a' h => ?_, hs.hole_sub⟩
      rcases h with h | ⟨ht, ha⟩
      · exact hs.ax_sub _ _ h
      · rw [ht, ha]
        obtain ⟨hpath, hax⟩ := hs.ax_sub _ _ hk
        exact ⟨Relation.ReflTransGen.head (hs.uses_sub _ _ hu) hpath, hax⟩
  | @depHole t k h0 hu hk =>
      refine ⟨hs.collect_closed, hs.collect_sub, hs.uses_sub, hs.ax_sub, fun t' h' h => ?_⟩
      rcases h with h | ⟨ht, hh0⟩
      · exact hs.hole_sub _ _ h
      · rw [ht, hh0]
        obtain ⟨hpath, hh⟩ := hs.hole_sub _ _ hk
        exact ⟨Relation.ReflTransGen.head (hs.uses_sub _ _ hu) hpath, hh⟩

theorem supportClosure_sound {edge : TTerm → TTerm → Prop} {isAx isHole : TTerm → Prop}
    {s₁ s₂ : SupportState} (hs : SupportSound edge isAx isHole s₁)
    (hsteps : Relation.ReflTransGen SupportStep s₁ s₂) :
    SupportSound edge isAx isHole s₂ := by
  induction hsteps with
  | refl => exact hs
  | tail _ hstep ih => exact supportStep_preserves_sound ih hstep

theorem supportClosure_no_axioms_holes {edge : TTerm → TTerm → Prop}
    {s₁ s₂ : SupportState}
    (hs : SupportSound edge (fun _ => False) (fun _ => False) s₁)
    (hsteps : Relation.ReflTransGen SupportStep s₁ s₂) :
    (∀ t ax, ¬ s₂.knownDepAx t ax) ∧ (∀ t h, ¬ s₂.knownDepHole t h) :=
  by
    have h := supportClosure_sound hs hsteps
    exact ⟨fun t ax ha => (h.ax_sub t ax ha).2, fun t h0 hh => (h.hole_sub t h0 hh).2⟩

/-! ## Part 8: Strategy adequacy bridge (`WeakHead`, `Lazily`, `AuthoredConversion`) -/

/-- Exact three-way agreement on well-formed propositions over closed acyclic definitions:
    `AuthoredConversion.authored` (the comparison derived from `MegalodonConversion.module`
    by `GSLT.Compilation.EvaluationComparison`), `PlainConversion.BetaEtaDeltaConv`, and
    `RuleModuleLazyConv.ConvLazy` accept the exact same pairs. -/
theorem authored_prop_conv_iff_convLazy {env : TermEnv}
    (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt)
    (s : AuthoredTerms.Spelling) (w : AuthoredConversion.Places)
    {ts : TpList} {a b : Tm}
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (propA : TmGenProp env ts a) (propB : TmGenProp env ts b) :
    (AuthoredConversion.authored (AuthoredConversion.definitions s env.tt)).language.Decides
        (w.write s a) (w.write s b) true ↔
      ConvLazy env.tt a b .t := by
  have h1 := AuthoredConversion.accepts_prop_iff (s := s)
    (AuthoredConversion.authored_reads (AuthoredConversion.definitions s env.tt))
    (AuthoredConversion.authored_atoms (AuthoredConversion.definitions s env.tt))
    typed acyclic w closedA closedB propA propB
  have h2 := ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_genProp_defAcyclic
    typed acyclic closedA closedB propA propB
  exact h1.trans h2.symm

/-- Exact three-way agreement on well-typed terms of equal type over closed acyclic definitions. -/
theorem authored_term_conv_iff_convLazy {env : TermEnv}
    (typed : WellTypedEnv env) (acyclic : DefAcyclic env.tt)
    (s : AuthoredTerms.Spelling) (w : AuthoredConversion.Places)
    {ts : TpList} {ty : Tp} {a b : Tm}
    (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (hasA : TmPlainInfer env ts a ty) (hasB : TmPlainInfer env ts b ty) :
    (AuthoredConversion.authored (AuthoredConversion.definitions s env.tt)).language.Decides
        (w.write s a) (w.write s b) true ↔
      ConvLazy env.tt a b .t := by
  have h1 := AuthoredConversion.accepts_iff (s := s)
    (AuthoredConversion.authored_reads (AuthoredConversion.definitions s env.tt))
    (AuthoredConversion.authored_atoms (AuthoredConversion.definitions s env.tt))
    typed acyclic w closedA closedB hasA hasB
  have h2 := ConvLazyDefAcyclic.convLazy_iff_betaEtaDeltaConv_plain_defAcyclic
    typed acyclic closedA closedB hasA hasB
  exact h1.trans h2.symm

/-- Untyped soundness of `AuthoredConversion.authored`: every accepted pair of closed terms
    is convertible in `PlainConversion.BetaEtaDeltaConv` and in `EvaluationComparison.Theory.Conv`. -/
theorem authored_accepted_convertible {tt : TermTrie} (closed : ClosedProtDefs tt)
    (s : AuthoredTerms.Spelling) (w : AuthoredConversion.Places)
    {a b : Tm} (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true)
    (acc : (AuthoredConversion.authored (AuthoredConversion.definitions s tt)).language.Decides
      (w.write s a) (w.write s b) true) :
    BetaEtaDeltaConv (defsOfTermTrie tt) (erase a) (erase b) ∧
      (AuthoredConversion.authored (AuthoredConversion.definitions s tt)).Conv
        (w.write s a) (w.write s b) := by
  have hd := (AuthoredConversion.decides_written (s := s)
    (AuthoredConversion.authored_reads (AuthoredConversion.definitions s tt))
    closed (AuthoredConversion.authored_atoms (AuthoredConversion.definitions s tt))
    w closedA closedB).mp acc
  exact ⟨DerivedComparison.accepted_convertible closed closedA closedB hd,
         Mettapedia.GSLT.Compilation.EvaluationComparison.Theory.accepted acc⟩

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.MegalodonKernelHelpers
