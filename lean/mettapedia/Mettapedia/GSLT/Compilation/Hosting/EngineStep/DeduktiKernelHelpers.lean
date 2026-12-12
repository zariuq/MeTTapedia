module

public import Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
public import Mettapedia.Logic.TierZero.Adequacy.Dedukti
public import Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations

/-!
# Translation, Scope, and Metatheory Helpers for `DeduktiKernel.tcalc`

Provides the shared Lean infrastructure connecting `TCalcSpec.Term` representations and
`TCalcSpec.Theory.SDerivable` scoped derivations of `DeduktiKernel.tcalc` to
`Mettapedia.Logic.TierZero.Adequacy.Dedukti`, `DeduktiScopedObligations`, and
`Mettapedia.GSLT.Dedukti`:

* **PTS profiles**: `cocProfile` (four-rule Calculus of Constructions product table) and
  `toProfile` mapping `coc` to `cocProfile` and all other tokens to `LFProfile.standardLF`,
  both `Functional` and above `standardLF` in the profile lattice.
* **Injective encodings**: `encTermNat` (`encTermNat_inj`), `natToBinChars`
  (`natToBinChars_inj`), and `encConst : TTerm → TTerm → String` (`encConst_inj`).
* **Single total translation & domain-free elaboration**: `toLFTerm?` translates all
  domain-annotated terms (`Srt`, `Const`, opened `fv`, `PVar`, `App`, `Pi`, `Lam`) into
  `LF.Term` de Bruijn syntax with exact HOAS renaming, opening, and beta-substitution laws;
  `Elab` extends `toLFTerm?` to domain-free `ULam` and coincides with `toLFTerm?` on all
  `noULam` terms (`elab_iff_toLFTerm?_of_noULam`).
* **Multi-arity cancellation**: `CancellableN θ c n`, coinciding with
  `DeduktiScopedObligations.Cancellable θ c` at arity `1`, discharged for undefined/static
  heads under `Confluent (Step θ) ∧ θ.Headed` via iterated `static_app_ports`.
* **Instantiation, stage-indexed type preservation (`StepSub`), and `HasType.inst_conv_sameTy`**:
  enables uncircular inductive verification of rewrite-rule type preservation along document
  admission order.
* **Domain-erased conversion (`ETerm`, `EStep`, `ErasedConv`)**: unconditional erasure target
  for domain-ignoring lambda conversion, plus left-linear lifting, confluence transfer, and
  typed Church-style conversion recovery.
* **Weak-head stuckness (`Stuck`)**: for negative convertibility assertions (`#ASSERTNOT`) on
  rule-free and orthogonal documents.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers

open TCalcSpec TCalcSpec.HigherOrder TCalcSpec.Theory
open Mettapedia.GSLT.Compilation.Hosting.EngineStep.RuleFileReader
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LF
open Mettapedia.GSLT.LanguageDef.LFTyping
  (Sig Decl sigT lookupType lookupBody lift subst subst0 Ctx ctxLookup)
open Mettapedia.GSLT.LanguageDef.LFProfile (Profile ProductRule Subsumed)
open Mettapedia.GSLT.LanguageDef.LFContextualBetaEta (Context)
open Mettapedia.GSLT.Dedukti
open Mettapedia.Logic.Relation (Confluent IsNormal)
open Mettapedia.Logic.TierZero.Adequacy.DeduktiScopedObligations (Cancellable static_app_ports)

abbrev TTerm := TCalcSpec.Term

/-! ## PTS profiles (`lf` vs `coc`) -/

/-- Calculus of Constructions four-rule product profile matching `pts/*` under `coc`. -/
def cocProfile : Profile where
  sortAxiom := LFProfile.typeAxiom
  products := [
    LFProfile.typeTypeType,
    LFProfile.typeKindKind,
    ⟨.kind, .type, .type⟩,
    LFProfile.kindKindKind
  ]

/-- Map an optional stored `(profile cur $p)` token to its PTS `Profile`. -/
def toProfile : Option TTerm → Profile
  | some (.app "coc" []) => cocProfile
  | _ => LFProfile.standardLF

theorem functional_standardLF : Functional LFProfile.standardLF := by
  intro r₁ hr₁ r₂ hr₂ hd hc
  simp only [LFProfile.standardLF, LFProfile.typeTypeType, LFProfile.typeKindKind,
    List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
  rcases hr₁ with rfl | rfl <;> rcases hr₂ with rfl | rfl <;> simp_all

theorem functional_cocProfile : Functional cocProfile := by
  intro r₁ hr₁ r₂ hr₂ hd hc
  simp only [cocProfile, LFProfile.typeTypeType, LFProfile.typeKindKind, LFProfile.kindKindKind,
    List.mem_cons, List.not_mem_nil, or_false] at hr₁ hr₂
  rcases hr₁ with rfl | rfl | rfl | rfl <;> rcases hr₂ with rfl | rfl | rfl | rfl <;> simp_all

theorem toProfile_functional (op : Option TTerm) : Functional (toProfile op) := by
  unfold toProfile
  split
  · exact functional_cocProfile
  · exact functional_standardLF

theorem standardLF_subsumed_coc : LFProfile.standardLF ⊑ cocProfile := by
  constructor
  · intro _ _ h; exact h
  · intro r hr
    simp only [LFProfile.standardLF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> simp [cocProfile]

theorem standardLF_subsumed_toProfile (op : Option TTerm) :
    LFProfile.standardLF ⊑ toProfile op := by
  unfold toProfile
  split
  · exact standardLF_subsumed_coc
  · exact LFProfile.Subsumed.refl _

theorem toProfile_sortAxiom (op : Option TTerm) (s : Srt) :
    (toProfile op).sortAxiom s = LFProfile.typeAxiom s := by
  unfold toProfile; split <;> rfl

theorem standardLF_prod_domain {r : ProductRule}
    (hr : r ∈ LFProfile.standardLF.products) : r.domain = .type := by
  simp only [LFProfile.standardLF, LFProfile.typeTypeType, LFProfile.typeKindKind,
    List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> rfl

/-! ## Elementary injective encodings (`Nat`, `Int`, `String`, `TTerm`, `Const`) -/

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

def natPair (a b : Nat) : Nat := tri (a + b) + b

theorem natPair_inj {a₁ b₁ a₂ b₂ : Nat} (h : natPair a₁ b₁ = natPair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold natPair at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_cases hlt : a₁ + b₁ < a₂ + b₂
    · have h1 : tri (a₁ + b₁ + 1) ≤ tri (a₂ + b₂) := tri_mono hlt
      rw [tri_succ] at h1; omega
    · by_cases hgt : a₂ + b₂ < a₁ + b₁
      · have h1 : tri (a₂ + b₂ + 1) ≤ tri (a₁ + b₁) := tri_mono hgt
        rw [tri_succ] at h1; omega
      · omega
  rw [hsum] at h; omega

def encInt : Int → Nat
  | .ofNat n => 2 * n
  | .negSucc n => 2 * n + 1

theorem encInt_inj {x y : Int} (h : encInt x = encInt y) : x = y := by
  cases x <;> cases y <;> simp only [encInt] at h ⊢ <;>
    (first | exact congrArg Int.ofNat (by omega) | exact congrArg Int.negSucc (by omega) | omega)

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
          obtain ⟨hx, hxs⟩ := natPair_inj h
          rw [hx, ih hxs]

def encString (s : String) : Nat :=
  encListNat (s.toList.map Char.toNat)

theorem encString_inj {s₁ s₂ : String} (h : encString s₁ = encString s₂) : s₁ = s₂ := by
  have hmap := encListNat_inj h
  have hchars : s₁.toList = s₂.toList := by
    have go : ∀ cs ds : List Char, cs.map Char.toNat = ds.map Char.toNat → cs = ds := by
      intro cs
      induction cs with
      | nil => intro ds hds; cases ds <;> simp_all
      | cons c cs ih =>
          intro ds hds
          cases ds with
          | nil => simp at hds
          | cons d ds =>
              simp only [List.map_cons, List.cons.injEq] at hds
              have hcd : c = d := by
                cases c with | mk cv _ => cases d with | mk dv _ =>
                  congr 1; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
                  simpa [Char.toNat] using hds.1
              rw [hcd, ih ds hds.2]
    exact go s₁.toList s₂.toList hmap
  exact String.ofList_toList (s := s₁) ▸ String.ofList_toList (s := s₂) ▸
    congrArg String.ofList hchars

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
  | .name k₁, .name k₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .var k₁, .var k₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .loc k₁, .loc k₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .fresh k₁, .fresh k₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .bvar k₁, .bvar k₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [hp]
  | .lam b₁, .lam b₂, h => by obtain ⟨_, hp⟩ := natPair_inj h; rw [encTermNat_inj hp]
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

theorem encTermListNat_inj : ∀ {a₁ a₂ : List TTerm}, encTermListNat a₁ = encTermListNat a₂ → a₁ = a₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [encTermListNat] at h
  | _ :: _, [], h => by simp [encTermListNat] at h
  | x :: xs, y :: ys, h => by
      simp only [encTermListNat, Nat.add_right_cancel_iff] at h
      obtain ⟨hx, hxs⟩ := natPair_inj h
      rw [encTermNat_inj hx, encTermListNat_inj hxs]
end

/-- Injective LSB binary encoding of `Nat` into `List Char`. -/
def natToBinChars (n : Nat) : List Char :=
  if h : n = 0 then []
  else (if n % 2 == 0 then '0' else '1') :: natToBinChars (n / 2)
termination_by n
decreasing_by omega

theorem natToBinChars_inj : ∀ {a b : Nat}, natToBinChars a = natToBinChars b → a = b := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b h
      by_cases ha : a = 0
      · subst ha
        by_cases hb : b = 0
        · exact hb.symm
        · unfold natToBinChars at h; simp [hb] at h
      · by_cases hb : b = 0
        · subst hb; unfold natToBinChars at h; simp [ha] at h
        · rw [natToBinChars.eq_def a, natToBinChars.eq_def b] at h
          simp only [ha, hb, ↓reduceDIte, List.cons.injEq] at h
          have hdiv : a / 2 = b / 2 := ih (a / 2) (by omega) h.2
          have hmod : a % 2 = b % 2 := by
            by_cases hm1 : a % 2 = 0 <;> by_cases hm2 : b % 2 = 0 <;> simp_all
          omega

/-- Injective encoding of a qualified Dedukti constant `(Const m c)` into `String`. -/
def encConst (m c : TTerm) : String :=
  String.ofList ('c' :: natToBinChars (natPair (encTermNat m) (encTermNat c)))

theorem encConst_inj {m₁ c₁ m₂ c₂ : TTerm} (h : encConst m₁ c₁ = encConst m₂ c₂) :
    m₁ = m₂ ∧ c₁ = c₂ := by
  unfold encConst at h
  have hl := congrArg String.toList h
  simp only [String.toList_ofList, List.cons.injEq, true_and] at hl
  have hp := natPair_inj (natToBinChars_inj hl)
  exact ⟨encTermNat_inj hp.1, encTermNat_inj hp.2⟩

/-- Decidable boolean equality on `TTerm`. -/
def termEqB (a b : TTerm) : Bool := TCalcSpec.Term.beq a b

theorem termEqB_iff (a b : TTerm) : termEqB a b = true ↔ a = b :=
  TCalcSpec.HigherOrder.termBeq_iff a b

/-! ## Scoped-context `SDerivable` soundness & fresh-name helpers -/

/-- Context-indexed premise validity for `TCalcSpec.Theory.ScopedPrem`. -/
def PremHoldsCtx {Fam J : Type} [DecidableEq Fam]
    (M : List (Fam × J) → J → Prop) : List (Fam × J) → ScopedPrem Fam J → Prop
  | Γ, .req j => M Γ j
  | Γ, .withAssump f a p => PremHoldsCtx M ((f, a) :: Γ) p
  | Γ, .reset fs p => PremHoldsCtx M (resetFams fs Γ) p
  | Γ, .empty fs => ∀ e ∈ Γ, e.1 ∉ fs
  | Γ, .all p => ∃ L : List Nat, ∀ x, x ∉ L → PremHoldsCtx M Γ (p x)

mutual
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
  | _, .withAssump _ _ _, .withAssump hq => by
      dsimp only [PremHoldsCtx]; exact sprem_sound_ctx hAssump hRule hq
  | _, .reset _ _, .reset hq => by
      dsimp only [PremHoldsCtx]; exact sprem_sound_ctx hAssump hRule hq
  | _, .empty _, .empty hem => hem
  | _, .all _, .all L hq => ⟨L, fun x hx => sprem_sound_ctx hAssump hRule (hq x hx)⟩
end

/-- Fresh generative name strictly above `bound` and every element of `avoid`. -/
def freshAbove (bound : Nat) (avoid : List Nat) : Nat :=
  avoid.foldl Nat.max bound + 1

private theorem foldl_max_ge_init (acc : Nat) (xs : List Nat) :
    acc ≤ xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => exact Nat.le_refl _
  | cons y ys ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

private theorem foldl_max_ge_mem {x acc : Nat} {xs : List Nat} (hx : x ∈ xs) :
    x ≤ xs.foldl Nat.max acc := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init _ _)
      · exact ih hmem

theorem le_freshAbove (bound : Nat) (avoid : List Nat) : bound ≤ freshAbove bound avoid := by
  unfold freshAbove; have := foldl_max_ge_init bound avoid; omega

theorem not_mem_freshAbove (bound : Nat) (avoid : List Nat) :
    freshAbove bound avoid ∉ avoid := by
  intro hmem
  have := foldl_max_ge_mem (acc := bound) hmem
  unfold freshAbove at this; omega

/-- Index lookup in a list of generative `Nat` names. -/
def idxOf? (x : Nat) : List Nat → Option Nat
  | [] => none
  | y :: ys => if x == y then some 0 else (idxOf? x ys).map (· + 1)

theorem idxOf?_lt {x : Nat} {xs : List Nat} {p : Nat} (h : idxOf? x xs = some p) :
    p < xs.length := by
  induction xs generalizing p with
  | nil => simp [idxOf?] at h
  | cons y ys ih =>
      unfold idxOf? at h
      split at h
      · cases h; simp
      · obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.mp h
        have := ih hq; simp; omega

theorem idxOf?_mem {x : Nat} {xs : List Nat} {p : Nat} (h : idxOf? x xs = some p) : x ∈ xs := by
  induction xs generalizing p with
  | nil => simp [idxOf?] at h
  | cons y ys ih =>
      unfold idxOf? at h
      by_cases hxy : x = y
      · subst hxy; exact List.mem_cons_self
      · simp [hxy] at h
        obtain ⟨q, hq, _⟩ := h
        exact List.mem_cons_of_mem _ (ih hq)

theorem idxOf?_cons_eq (x : Nat) (xs : List Nat) : idxOf? x (x :: xs) = some 0 := by
  simp [idxOf?]

theorem idxOf?_cons_ne {x y : Nat} (hne : x ≠ y) (xs : List Nat) :
    idxOf? x (y :: xs) = (idxOf? x xs).map (· + 1) := by
  simp [idxOf?, hne]

theorem idxOf?_eq_none_of_not_mem {x : Nat} {xs : List Nat} (h : x ∉ xs) :
    idxOf? x xs = none := by
  cases heq : idxOf? x xs with
  | none => rfl
  | some p => exact absurd (idxOf?_mem heq) h

theorem idxOf?_getElem? {x : Nat} {xs : List Nat} {p : Nat} (h : idxOf? x xs = some p) :
    xs[p]? = some x := by
  induction xs generalizing p with
  | nil => simp [idxOf?] at h
  | cons y ys ih =>
      unfold idxOf? at h
      by_cases hxy : x = y
      · subst hxy; simp at h; cases h; rfl
      · simp [hxy] at h
        obtain ⟨q, hq, rfl⟩ := h
        simpa using ih hq

theorem idxOf?_append_left {x : Nat} {xs ys : List Nat} {p : Nat}
    (h : idxOf? x xs = some p) : idxOf? x (xs ++ ys) = some p := by
  induction xs generalizing p with
  | nil => simp [idxOf?] at h
  | cons z zs ih =>
      unfold idxOf? at h
      by_cases hxz : x = z
      · subst hxz; simp at h; cases h; simp [idxOf?]
      · simp [hxz] at h
        obtain ⟨q, hq, rfl⟩ := h
        simp [idxOf?, hxz, ih hq]

/-! ## Closed-atom, HOAS renaming/substitution, and syntactic predicates -/

/-- A closed syntactic atom (identifier/module/pvar key): no dangling `.bvar`s, no `.name`s. -/
def closedAtom (t : TTerm) : Bool :=
  locallyClosed 0 t && (namesOf t).isEmpty

theorem list_isEmpty_eq_true_iff {α : Type} {xs : List α} : xs.isEmpty = true ↔ xs = [] := by
  cases xs <;> simp

theorem closedAtom_of_namesBelow_zero {t : TTerm}
    (hlc : locallyClosed 0 t = true) (hnb : namesBelow 0 t) : closedAtom t = true := by
  simp only [closedAtom, hlc, Bool.true_and, list_isEmpty_eq_true_iff]
  exact namesBelow_zero_iff.mp hnb

mutual
theorem hoRen_of_locallyClosed (F : Nat → Nat) :
    ∀ {d : Nat} {t : TTerm}, (∀ i < d, F i = i) → locallyClosed d t = true → hoRen F t = t
  | d, .bvar i, hF, hlc => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp [hoRen, hF i hlc]
  | d, .lam b, hF, hlc => by
      simp only [locallyClosed] at hlc
      simp only [hoRen]
      congr 1
      apply hoRen_of_locallyClosed (hoUp F) (d := d + 1) _ hlc
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp [hoUp, hF j (by omega)]
  | d, .app f args, hF, hlc => by
      simp only [locallyClosed] at hlc
      simp only [hoRen]
      congr 1
      exact hoRenList_of_locallyClosed F hF hlc
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _
  | _, .var _, _, _ | _, .loc _, _, _ | _, .fresh _, _, _ => rfl

theorem hoRenList_of_locallyClosed (F : Nat → Nat) :
    ∀ {d : Nat} {ts : List TTerm}, (∀ i < d, F i = i) →
      locallyClosedList d ts = true → hoRenList F ts = ts
  | _, [], _, _ => rfl
  | d, t :: ts, hF, hlc => by
      simp only [locallyClosedList, Bool.and_eq_true] at hlc
      simp [hoRenList, hoRen_of_locallyClosed F hF hlc.1, hoRenList_of_locallyClosed F hF hlc.2]
end

mutual
theorem hoSubst_of_locallyClosed (S : Nat → TTerm) :
    ∀ {d : Nat} {t : TTerm}, (∀ i < d, S i = .bvar i) →
      locallyClosed d t = true → hoSubst S t = t
  | d, .bvar i, hS, hlc => by
      simp only [locallyClosed, decide_eq_true_eq] at hlc
      simp [hoSubst, hS i hlc]
  | d, .lam b, hS, hlc => by
      simp only [locallyClosed] at hlc
      simp only [hoSubst]
      congr 1
      apply hoSubst_of_locallyClosed (hoUpS S) (d := d + 1) _ hlc
      intro i hi
      cases i with
      | zero => rfl
      | succ j => simp [hoUpS, hS j (by omega), hoRen]
  | d, .app f args, hS, hlc => by
      simp only [locallyClosed] at hlc
      simp only [hoSubst]
      congr 1
      exact hoSubstList_of_locallyClosed S hS hlc
  | _, .code _, _, _ | _, .str _, _, _ | _, .name _, _, _
  | _, .var _, _, _ | _, .loc _, _, _ | _, .fresh _, _, _ => rfl

theorem hoSubstList_of_locallyClosed (S : Nat → TTerm) :
    ∀ {d : Nat} {ts : List TTerm}, (∀ i < d, S i = .bvar i) →
      locallyClosedList d ts = true → hoSubstList S ts = ts
  | _, [], _, _ => rfl
  | d, t :: ts, hS, hlc => by
      simp only [locallyClosedList, Bool.and_eq_true] at hlc
      simp [hoSubstList, hoSubst_of_locallyClosed S hS hlc.1,
        hoSubstList_of_locallyClosed S hS hlc.2]
end

theorem hoRen_of_closedAtom (F : Nat → Nat) {t : TTerm} (h : closedAtom t = true) :
    hoRen F t = t := by
  simp only [closedAtom, Bool.and_eq_true] at h
  exact hoRen_of_locallyClosed F (fun _ hi => by omega) h.1

theorem hoSubst_of_closedAtom (S : Nat → TTerm) {t : TTerm} (h : closedAtom t = true) :
    hoSubst S t = t := by
  simp only [closedAtom, Bool.and_eq_true] at h
  exact hoSubst_of_locallyClosed S (fun _ hi => by omega) h.1

mutual
theorem hoRen_comp (F G : Nat → Nat) : ∀ t : TTerm,
    hoRen F (hoRen G t) = hoRen (fun i => F (G i)) t
  | .bvar _ => rfl
  | .lam b => by
      simp only [hoRen]; congr 1
      rw [hoRen_comp (hoUp F) (hoUp G) b]
      congr 1; funext i; cases i <;> rfl
  | .app f args => by simp only [hoRen, hoRenList_comp]
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoRenList_comp (F G : Nat → Nat) : ∀ ts : List TTerm,
    hoRenList F (hoRenList G ts) = hoRenList (fun i => F (G i)) ts
  | [] => rfl
  | t :: ts => by simp [hoRenList, hoRen_comp, hoRenList_comp]
end

mutual
theorem hoRen_id : ∀ t : TTerm, hoRen (fun i => i) t = t
  | .bvar _ => rfl
  | .lam b => by
      simp only [hoRen]; congr 1
      have h : hoUp (fun i => i) = (fun i => i) := by funext i; cases i <;> rfl
      rw [h, hoRen_id b]
  | .app f args => by simp only [hoRen, hoRenList_id]
  | .code _ | .str _ | .name _ | .var _ | .loc _ | .fresh _ => rfl

theorem hoRenList_id : ∀ ts : List TTerm, hoRenList (fun i => i) ts = ts
  | [] => rfl
  | t :: ts => by simp [hoRenList, hoRen_id, hoRenList_id]
end

/-- `noULam t = true` iff the Dedukti term `t` contains no `ULam` node in term position. -/
def noULam : TTerm → Bool
  | .app "App" [f, u] => noULam f && noULam u
  | .app "Pi" [a, .lam b] => noULam a && noULam b
  | .app "Lam" [a, .lam b] => noULam a && noULam b
  | .app "ULam" _ => false
  | _ => true

/-- `noPVar t = true` iff the Dedukti term `t` contains no `PVar` node in term position. -/
def noPVar : TTerm → Bool
  | .app "App" [f, u] => noPVar f && noPVar u
  | .app "Pi" [a, .lam b] => noPVar a && noPVar b
  | .app "Lam" [a, .lam b] => noPVar a && noPVar b
  | .app "ULam" [.lam b] => noPVar b
  | .app "PVar" _ => false
  | _ => true

/-- `noFv t = true` iff `t` contains no generative `fv` name. -/
def noFv (t : TTerm) : Bool := (namesOf t).isEmpty

theorem not_mem_namesOf_of_noFv {t : TTerm} (h : noFv t = true) (k : Nat) :
    k ∉ namesOf t := by
  rw [noFv, list_isEmpty_eq_true_iff] at h; rw [h]; exact List.not_mem_nil

/-- Extract `.lam body` when `hoSW τ 0 (.app "@apply" [.loc i, u])` is not stuck at `"@apply"`. -/
theorem lam_of_hoSW_apply_ne {τ : HOSolution} {i : Nat} {u res : TTerm}
    (h : hoSW τ 0 (.app "@apply" [.loc i, u]) = res)
    (hne : ∀ args, res ≠ .app "@apply" args) :
    ∃ body, τ (.vLocal i) = some (.lam body) := by
  simp only [hoSW, hoSWList, hoSWAppFrom, ↓reduceIte, hoKeyOf, hoSWApply] at h
  cases hτ : τ (.vLocal i) with
  | none => rw [hτ] at h; exact (hne _ h.symm).elim
  | some v =>
      rw [hτ] at h
      cases v with
      | lam b => exact ⟨b, rfl⟩
      | app _ _ | code _ | str _ | name _ | var _ | loc _ | fresh _ | bvar _ =>
          simp [hoPeel] at h; exact (hne _ h.symm).elim

/-! ## Single total translation `toLFTerm?` and domain-free elaboration `Elab` -/

/-- Single canonical translation of domain-annotated Dedukti `TCalcSpec.Term`s into
    `LF.Term`.
    Index layout under `d` local `.bvar` binders and free generative list `gs`:
    * `0 .. d - 1`: local `.bvar j`
    * `d .. d + gs.length - 1`: opened eigenvariable `freshAtom k` at `idxOf? k gs = some p`
    * `d + gs.length + encTermNat k`: pattern variable `(PVar k)`. -/
def toLFTerm? (d : Nat) (gs : List Nat) : TTerm → Option LF.Term
  | .bvar j => if j < d then some (.var j) else none
  | .app "Srt" [.app "type" []] => some (.srt .type)
  | .app "Srt" [.app "kind" []] => some (.srt .kind)
  | .app "Const" [m, c] =>
      if closedAtom m && closedAtom c then some (.con (encConst m c)) else none
  | .app "fv" [.app "lv" [.name k]] =>
      (idxOf? k gs).map (fun p => .var (d + p))
  | .app "PVar" [k] =>
      if closedAtom k then some (.var (d + gs.length + encTermNat k)) else none
  | .app "App" [f, u] =>
      match toLFTerm? d gs f, toLFTerm? d gs u with
      | some ef, some eu => some (.app ef eu)
      | _, _ => none
  | .app "Pi" [a, .lam b] =>
      match toLFTerm? d gs a, toLFTerm? (d + 1) gs b with
      | some ea, some eb => some (.pi ea eb)
      | _, _ => none
  | .app "Lam" [a, .lam b] =>
      match toLFTerm? d gs a, toLFTerm? (d + 1) gs b with
      | some ea, some eb => some (.lam ea eb)
      | _, _ => none
  | _ => none

/-- Church-style elaboration extending `toLFTerm?` to domain-free `ULam` (`x => b`).
    On every `noULam` term, `Elab d gs t e ↔ toLFTerm? d gs t = some e`. -/
inductive Elab : Nat → List Nat → TTerm → LF.Term → Prop where
  | bvar {d gs j} (h : j < d) : Elab d gs (.bvar j) (.var j)
  | srtType {d gs} : Elab d gs (.app "Srt" [.app "type" []]) (.srt .type)
  | srtKind {d gs} : Elab d gs (.app "Srt" [.app "kind" []]) (.srt .kind)
  | const {d gs m c} (hm : closedAtom m = true) (hc : closedAtom c = true) :
      Elab d gs (.app "Const" [m, c]) (.con (encConst m c))
  | fv {d gs k p} (h : idxOf? k gs = some p) :
      Elab d gs (freshAtom k) (.var (d + p))
  | pvar {d gs k} (hk : closedAtom k = true) :
      Elab d gs (.app "PVar" [k]) (.var (d + gs.length + encTermNat k))
  | app {d gs f u ef eu} : Elab d gs f ef → Elab d gs u eu →
      Elab d gs (.app "App" [f, u]) (.app ef eu)
  | pi {d gs a b ea eb} : Elab d gs a ea → Elab (d + 1) gs b eb →
      Elab d gs (.app "Pi" [a, .lam b]) (.pi ea eb)
  | lam {d gs a b ea eb} : Elab d gs a ea → Elab (d + 1) gs b eb →
      Elab d gs (.app "Lam" [a, .lam b]) (.lam ea eb)
  | ulam {d gs b ea eb} : Elab (d + 1) gs b eb →
      Elab d gs (.app "ULam" [.lam b]) (.lam ea eb)

private theorem str_ne_app {s₁ s₂ : String} {a₁ a₂ : List TTerm}
    (h : TCalcSpec.Term.app s₁ a₁ = TCalcSpec.Term.app s₂ a₂) (hne : s₁ ≠ s₂) : False :=
  hne (TCalcSpec.Term.app.inj h).1

theorem elab_ne_apply {d gs args e} : ¬ Elab d gs (.app "@apply" args) e := by
  intro h
  generalize ht : TCalcSpec.Term.app "@apply" args = t at h
  cases h with
  | bvar _ => cases ht
  | _ => exact str_ne_app ht (by decide)

theorem Elab.inv_bvar {d gs j e} (h : Elab d gs (.bvar j) e) : j < d ∧ e = .var j := by
  generalize ht : TCalcSpec.Term.bvar j = t at h
  cases h with
  | bvar hj => cases ht; exact ⟨hj, rfl⟩
  | _ => cases ht

theorem Elab.inv_srt {d gs s e} (h : Elab d gs (.app "Srt" [s]) e) :
    (s = .app "type" [] ∧ e = .srt .type) ∨ (s = .app "kind" [] ∧ e = .srt .kind) := by
  generalize ht : TCalcSpec.Term.app "Srt" [s] = t at h
  cases h with
  | srtType => obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht; cases ha; exact Or.inl ⟨rfl, rfl⟩
  | srtKind => obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht; cases ha; exact Or.inr ⟨rfl, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_const {d gs m c e} (h : Elab d gs (.app "Const" [m, c]) e) :
    closedAtom m = true ∧ closedAtom c = true ∧ e = .con (encConst m c) := by
  generalize ht : TCalcSpec.Term.app "Const" [m, c] = t at h
  cases h with
  | const hm hc =>
      obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht; cases ha; exact ⟨hm, hc, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_fv {d gs k e} (h : Elab d gs (freshAtom k) e) :
    ∃ p, idxOf? k gs = some p ∧ e = .var (d + p) := by
  generalize ht : freshAtom k = t at h
  cases h with
  | @fv _ _ k' p hp =>
      obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht
      have hlv : TCalcSpec.Term.app "lv" [.name k] = .app "lv" [.name k'] :=
        (List.cons.inj ha).1
      have hnm : TCalcSpec.Term.name k = .name k' :=
        (List.cons.inj (TCalcSpec.Term.app.inj hlv).2).1
      cases hnm
      exact ⟨p, hp, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_pvar {d gs k e} (h : Elab d gs (.app "PVar" [k]) e) :
    closedAtom k = true ∧ e = .var (d + gs.length + encTermNat k) := by
  generalize ht : TCalcSpec.Term.app "PVar" [k] = t at h
  cases h with
  | pvar hk => obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht; cases ha; exact ⟨hk, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_app {d gs f u e} (h : Elab d gs (.app "App" [f, u]) e) :
    ∃ ef eu, Elab d gs f ef ∧ Elab d gs u eu ∧ e = .app ef eu := by
  generalize ht : TCalcSpec.Term.app "App" [f, u] = t at h
  cases h with
  | app hf hu => obtain ⟨_, ha⟩ := TCalcSpec.Term.app.inj ht; cases ha; exact ⟨_, _, hf, hu, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_pi {d gs a b e} (h : Elab d gs (.app "Pi" [a, b]) e) :
    ∃ bb ea eb, b = .lam bb ∧ Elab d gs a ea ∧ Elab (d + 1) gs bb eb ∧ e = .pi ea eb := by
  generalize ht : TCalcSpec.Term.app "Pi" [a, b] = t at h
  cases h with
  | pi ha hb => obtain ⟨_, ha'⟩ := TCalcSpec.Term.app.inj ht; cases ha'; exact ⟨_, _, _, rfl, ha, hb, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_lam {d gs a b e} (h : Elab d gs (.app "Lam" [a, b]) e) :
    ∃ bb ea eb, b = .lam bb ∧ Elab d gs a ea ∧ Elab (d + 1) gs bb eb ∧ e = .lam ea eb := by
  generalize ht : TCalcSpec.Term.app "Lam" [a, b] = t at h
  cases h with
  | lam ha hb => obtain ⟨_, ha'⟩ := TCalcSpec.Term.app.inj ht; cases ha'; exact ⟨_, _, _, rfl, ha, hb, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem Elab.inv_ulam {d gs b e} (h : Elab d gs (.app "ULam" [b]) e) :
    ∃ bb ea eb, b = .lam bb ∧ Elab (d + 1) gs bb eb ∧ e = .lam ea eb := by
  generalize ht : TCalcSpec.Term.app "ULam" [b] = t at h
  cases h with
  | ulam hb => obtain ⟨_, ha'⟩ := TCalcSpec.Term.app.inj ht; cases ha'; exact ⟨_, _, _, rfl, hb, rfl⟩
  | bvar _ => cases ht
  | _ => exact (str_ne_app ht (by decide)).elim

theorem elab_of_toLFTerm? {d gs t e} (h : toLFTerm? d gs t = some e) : Elab d gs t e := by
  unfold toLFTerm? at h
  split at h
  · split at h
    · cases h; exact .bvar ‹_›
    · cases h
  · cases h; exact .srtType
  · cases h; exact .srtKind
  · split at h
    · rename_i hmc; simp only [Bool.and_eq_true] at hmc; cases h; exact .const hmc.1 hmc.2
    · cases h
  · obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.mp h; exact .fv hp
  · split at h
    · cases h; exact .pvar ‹_›
    · cases h
  · rename_i f u
    cases hf : toLFTerm? d gs f <;> cases hu : toLFTerm? d gs u <;> simp [hf, hu] at h
    cases h; exact .app (elab_of_toLFTerm? hf) (elab_of_toLFTerm? hu)
  · rename_i a b
    cases ha : toLFTerm? d gs a <;> cases hb : toLFTerm? (d + 1) gs b <;> simp [ha, hb] at h
    cases h; exact .pi (elab_of_toLFTerm? ha) (elab_of_toLFTerm? hb)
  · rename_i a b
    cases ha : toLFTerm? d gs a <;> cases hb : toLFTerm? (d + 1) gs b <;> simp [ha, hb] at h
    cases h; exact .lam (elab_of_toLFTerm? ha) (elab_of_toLFTerm? hb)
  · cases h
termination_by sizeOf t

theorem toLFTerm?_of_elab_noULam {d gs t e} (he : Elab d gs t e) (hn : noULam t = true) :
    toLFTerm? d gs t = some e := by
  induction he with
  | bvar h => simp [toLFTerm?, h]
  | srtType => rfl
  | srtKind => rfl
  | const hm hc => simp [toLFTerm?, hm, hc]
  | fv h => simp [toLFTerm?, freshAtom, h]
  | pvar hk => simp [toLFTerm?, hk]
  | app _ _ ihf ihu =>
      simp only [noULam, Bool.and_eq_true] at hn
      simp [toLFTerm?, ihf hn.1, ihu hn.2]
  | pi _ _ iha ihb =>
      simp only [noULam, Bool.and_eq_true] at hn
      simp [toLFTerm?, iha hn.1, ihb hn.2]
  | lam _ _ iha ihb =>
      simp only [noULam, Bool.and_eq_true] at hn
      simp [toLFTerm?, iha hn.1, ihb hn.2]
  | ulam _ => simp [noULam] at hn

theorem elab_iff_toLFTerm?_of_noULam {d gs t e} (hn : noULam t = true) :
    Elab d gs t e ↔ toLFTerm? d gs t = some e :=
  ⟨fun he => toLFTerm?_of_elab_noULam he hn, elab_of_toLFTerm?⟩

theorem elab_unique_of_noULam {d gs t e₁ e₂} (h₁ : Elab d gs t e₁) (h₂ : Elab d gs t e₂)
    (hn : noULam t = true) : e₁ = e₂ :=
  Option.some.inj ((toLFTerm?_of_elab_noULam h₁ hn).symm.trans (toLFTerm?_of_elab_noULam h₂ hn))

theorem toLFTerm?_noULam {d gs t e} (h : toLFTerm? d gs t = some e) : noULam t = true := by
  unfold toLFTerm? at h
  split at h
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rename_i f u
    cases hf : toLFTerm? d gs f <;> cases hu : toLFTerm? d gs u <;> simp [hf, hu] at h
    simp [noULam, toLFTerm?_noULam hf, toLFTerm?_noULam hu]
  · rename_i a b
    cases ha : toLFTerm? d gs a <;> cases hb : toLFTerm? (d + 1) gs b <;> simp [ha, hb] at h
    simp [noULam, toLFTerm?_noULam ha, toLFTerm?_noULam hb]
  · rename_i a b
    cases ha : toLFTerm? d gs a <;> cases hb : toLFTerm? (d + 1) gs b <;> simp [ha, hb] at h
    simp [noULam, toLFTerm?_noULam ha, toLFTerm?_noULam hb]
  · cases h
termination_by sizeOf t

theorem elab_locallyClosed {d gs t e} (he : Elab d gs t e) : locallyClosed d t = true := by
  induction he with
  | bvar h => simp [RuleFileReader.locallyClosed, h]
  | srtType => rfl
  | srtKind => rfl
  | const hm hc =>
      simp only [closedAtom, Bool.and_eq_true] at hm hc
      simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList,
        locallyClosed_mono (Nat.zero_le _) _ hm.1, locallyClosed_mono (Nat.zero_le _) _ hc.1]
  | fv _ => rfl
  | pvar hk =>
      simp only [closedAtom, Bool.and_eq_true] at hk
      simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList,
        locallyClosed_mono (Nat.zero_le _) _ hk.1]
  | app _ _ ihf ihu => simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList, ihf, ihu]
  | pi _ _ iha ihb => simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList, iha, ihb]
  | lam _ _ iha ihb => simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList, iha, ihb]
  | ulam _ ihb => simp [RuleFileReader.locallyClosed, RuleFileReader.locallyClosedList, ihb]

theorem elab_namesOf_subset {d gs t e} (he : Elab d gs t e) :
    ∀ x ∈ namesOf t, x ∈ gs := by
  induction he with
  | bvar _ | srtType | srtKind => intro x hx; cases hx
  | const hm hc =>
      simp only [closedAtom, Bool.and_eq_true, list_isEmpty_eq_true_iff] at hm hc
      intro x hx; simp [namesOf, namesOfList, hm.2, hc.2] at hx
  | fv h =>
      intro x hx
      rw [namesOf_freshAtom, List.mem_singleton] at hx
      subst hx; exact idxOf?_mem h
  | pvar hk =>
      simp only [closedAtom, Bool.and_eq_true, list_isEmpty_eq_true_iff] at hk
      intro x hx; simp [namesOf, namesOfList, hk.2] at hx
  | app _ _ ihf ihu =>
      intro x hx
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact ihf x h1
      · exact ihu x h2
  | pi _ _ iha ihb | lam _ _ iha ihb =>
      intro x hx
      simp only [namesOf, namesOfList, List.append_nil, List.mem_append] at hx
      rcases hx with h1 | h2
      · exact iha x h1
      · exact ihb x h2
  | ulam _ ihb =>
      intro x hx
      simp only [namesOf, namesOfList, List.append_nil] at hx
      exact ihb x hx

theorem toLFTerm?_wellScoped_of_noPVar {d gs t e}
    (he : toLFTerm? d gs t = some e) (hnp : noPVar t = true) :
    WellScoped (d + gs.length) e := by
  have go : ∀ {d gs t e}, Elab d gs t e → noULam t = true → noPVar t = true →
      WellScoped (d + gs.length) e := by
    intro d gs t e hel hnu hnp
    induction hel with
    | bvar h => exact .var (by omega)
    | srtType | srtKind => exact .srt
    | const _ _ => exact .con
    | fv h => exact .var (by have := idxOf?_lt h; omega)
    | pvar _ => simp [noPVar] at hnp
    | app _ _ ihf ihu =>
        simp only [noULam, Bool.and_eq_true] at hnu
        simp only [noPVar, Bool.and_eq_true] at hnp
        exact .app (ihf hnu.1 hnp.1) (ihu hnu.2 hnp.2)
    | pi _ _ iha ihb =>
        simp only [noULam, Bool.and_eq_true] at hnu
        simp only [noPVar, Bool.and_eq_true] at hnp
        refine .pi (iha hnu.1 hnp.1) ?_
        simpa [Nat.add_right_comm] using ihb hnu.2 hnp.2
    | lam _ _ iha ihb =>
        simp only [noULam, Bool.and_eq_true] at hnu
        simp only [noPVar, Bool.and_eq_true] at hnp
        refine .lam (iha hnu.1 hnp.1) ?_
        simpa [Nat.add_right_comm] using ihb hnu.2 hnp.2
    | ulam _ => simp [noULam] at hnu
  exact go (elab_of_toLFTerm? he) (toLFTerm?_noULam he) hnp

theorem toLFTerm?_closed {t e} (h : toLFTerm? 0 [] t = some e) (hnp : noPVar t = true) :
    Closed e :=
  toLFTerm?_wellScoped_of_noPVar h hnp

/-! ## HOAS lifting, opening, and beta-substitution laws for `Elab` and `toLFTerm?` -/

/-- Lift an `Elab` derivation by prepending an unused name `k ∉ gs` at depth `d`. -/
theorem Elab.cons_gs {d gs k t e} (he : Elab d gs t e) (hk : k ∉ gs) :
    Elab d (k :: gs) t (lift 1 d e) := by
  induction he with
  | bvar h => simp [lift, h]; exact .bvar h
  | srtType => exact .srtType
  | srtKind => exact .srtKind
  | const hm hc => exact .const hm hc
  | @fv d' gs' x p h =>
      have hne : x ≠ k := fun hxk => hk (hxk ▸ idxOf?_mem h)
      have hge : ¬ d' + p < d' := by omega
      simp only [lift, hge, ↓reduceIte]
      have hidx : idxOf? x (k :: gs') = some (p + 1) := by rw [idxOf?_cons_ne hne, h]; rfl
      simpa [Nat.add_assoc] using Elab.fv (d := d') hidx
  | @pvar d' gs' j hj =>
      have hge : ¬ d' + gs'.length + encTermNat j < d' := by omega
      simp only [lift, hge, ↓reduceIte]
      have heq : d' + gs'.length + encTermNat j + 1 = d' + (k :: gs').length + encTermNat j := by
        simp; omega
      rw [heq]; exact .pvar hj
  | app _ _ ihf ihu => exact .app (ihf hk) (ihu hk)
  | pi _ _ iha ihb => exact .pi (iha hk) (ihb hk)
  | lam _ _ iha ihb => exact .lam (iha hk) (ihb hk)
  | ulam _ ihb => exact .ulam (ihb hk)

theorem toLFTerm?_cons_gs {d gs k t e} (h : toLFTerm? d gs t = some e) (hk : k ∉ gs) :
    toLFTerm? d (k :: gs) t = some (lift 1 d e) :=
  toLFTerm?_of_elab_noULam ((elab_of_toLFTerm? h).cons_gs hk) (toLFTerm?_noULam h)

private theorem elab_weaken_nil_aux {d gs₀ t e} (he : Elab d gs₀ t e) :
    gs₀ = [] → ∀ gs : List Nat, Elab d gs t (lift gs.length d e) := by
  induction he with
  | bvar h => intro _ gs; simp [lift, h]; exact .bvar h
  | srtType => intro _ gs; exact .srtType
  | srtKind => intro _ gs; exact .srtKind
  | const hm hc => intro _ gs; exact .const hm hc
  | fv h => intro hnil; subst hnil; simp [idxOf?] at h
  | @pvar d' gs' j hj =>
      intro hnil gs; subst hnil
      simp only [List.length_nil, Nat.add_zero]
      have hge : ¬ d' + encTermNat j < d' := by omega
      simp only [lift, hge, ↓reduceIte]
      have heq : d' + encTermNat j + gs.length = d' + gs.length + encTermNat j := by omega
      rw [heq]; exact .pvar hj
  | app _ _ ihf ihu => intro hnil gs; exact .app (ihf hnil gs) (ihu hnil gs)
  | pi _ _ iha ihb => intro hnil gs; exact .pi (iha hnil gs) (ihb hnil gs)
  | lam _ _ iha ihb => intro hnil gs; exact .lam (iha hnil gs) (ihb hnil gs)
  | ulam _ ihb => intro hnil gs; exact .ulam (ihb hnil gs)

/-- Lift a `noFv` `Elab` derivation from `[]` to any generative context `gs`. -/
theorem Elab.weaken_nil {d t e} (he : Elab d [] t e) (gs : List Nat) :
    Elab d gs t (lift gs.length d e) :=
  elab_weaken_nil_aux he rfl gs

theorem toLFTerm?_weaken_nil {d t e} (h : toLFTerm? d [] t = some e) (gs : List Nat) :
    toLFTerm? d gs t = some (lift gs.length d e) :=
  toLFTerm?_of_elab_noULam ((elab_of_toLFTerm? h).weaken_nil gs) (toLFTerm?_noULam h)

/-- Drop a trailing/unused `gs` name from `Elab` when `k ∉ namesOf t`. -/
theorem Elab.weaken_append_noPVar {d gs₁ gs₂ t e}
    (he : Elab d gs₁ t e) (hnp : noPVar t = true) :
    Elab d (gs₁ ++ gs₂) t e := by
  induction he with
  | bvar h => exact .bvar h
  | srtType => exact .srtType
  | srtKind => exact .srtKind
  | const hm hc => exact .const hm hc
  | fv h => exact .fv (idxOf?_append_left h)
  | pvar _ => simp [noPVar] at hnp
  | app _ _ ihf ihu =>
      simp only [noPVar, Bool.and_eq_true] at hnp
      exact .app (ihf hnp.1) (ihu hnp.2)
  | pi _ _ iha ihb =>
      simp only [noPVar, Bool.and_eq_true] at hnp
      exact .pi (iha hnp.1) (ihb hnp.2)
  | lam _ _ iha ihb =>
      simp only [noPVar, Bool.and_eq_true] at hnp
      exact .lam (iha hnp.1) (ihb hnp.2)
  | ulam _ ihb =>
      simp only [noPVar] at hnp
      exact .ulam (ihb hnp)

/-- Depth shift under renaming `fun i => i + k` (for locally closed terms, `hoRen` is a no-op). -/
theorem Elab.lift_depth {c d gs t e} (he : Elab c gs t e) :
    Elab (d + c) gs (hoRen (fun i => if i < c then i else i + d) t) (lift d c e) := by
  induction he with
  | @bvar c' gs' j hj =>
      simp [hoRen, lift, hj]; exact .bvar (by omega)
  | srtType => exact .srtType
  | srtKind => exact .srtKind
  | @const c' gs' m cn hm hc =>
      simp only [hoRen, hoRenList, hoRen_of_closedAtom _ hm, hoRen_of_closedAtom _ hc, lift]
      exact .const hm hc
  | @fv c' gs' x p h =>
      have hge : ¬ c' + p < c' := by omega
      simp only [freshAtom, hoRen, hoRenList, lift, hge, ↓reduceIte]
      have heq : c' + p + d = (d + c') + p := by omega
      rw [heq]; exact .fv h
  | @pvar c' gs' j hj =>
      have hge : ¬ c' + gs'.length + encTermNat j < c' := by omega
      simp only [hoRen, hoRenList, hoRen_of_closedAtom _ hj, lift, hge, ↓reduceIte]
      have heq : c' + gs'.length + encTermNat j + d = (d + c') + gs'.length + encTermNat j := by
        omega
      rw [heq]; exact .pvar hj
  | app _ _ ihf ihu => exact .app ihf ihu
  | @pi c' gs' a b ea eb _ _ iha ihb =>
      have hup : hoUp (fun i => if i < c' then i else i + d) =
          (fun i => if i < c' + 1 then i else i + d) := by
        funext i; cases i with
        | zero => rfl
        | succ j =>
            simp only [hoUp]
            by_cases hj : j < c' <;> simp [hj]; omega
      simp only [hoRen, hoRenList, hup, lift]
      exact .pi iha ihb
  | @lam c' gs' a b ea eb _ _ iha ihb =>
      have hup : hoUp (fun i => if i < c' then i else i + d) =
          (fun i => if i < c' + 1 then i else i + d) := by
        funext i; cases i with
        | zero => rfl
        | succ j =>
            simp only [hoUp]
            by_cases hj : j < c' <;> simp [hj]; omega
      simp only [hoRen, hoRenList, hup, lift]
      exact .lam iha ihb
  | @ulam c' gs' b ea eb _ ihb =>
      have hup : hoUp (fun i => if i < c' then i else i + d) =
          (fun i => if i < c' + 1 then i else i + d) := by
        funext i; cases i with
        | zero => rfl
        | succ j =>
            simp only [hoUp]
            by_cases hj : j < c' <;> simp [hj]; omega
      simp only [hoRen, hoRenList, hup, lift]
      exact .ulam ihb

theorem Elab.lift_zero_depth {d gs t e} (he : Elab 0 gs t e) :
    Elab d gs t (lift d 0 e) := by
  have h := he.lift_depth (d := d)
  have hlc : locallyClosed 0 t = true := elab_locallyClosed he
  have hren : hoRen (fun i => if i < 0 then i else i + d) t = t :=
    hoRen_of_locallyClosed _ (fun _ hi => by omega) hlc
  rw [hren] at h; simpa using h

/-- Opening map replacing `.bvar d` with `freshAtom k` and shifting `i > d` down by `1`. -/
def openAt (d k : Nat) (i : Nat) : TTerm :=
  if i < d then .bvar i else if i == d then freshAtom k else .bvar (i - 1)

theorem hoUpS_openAt (d k : Nat) : hoUpS (openAt d k) = openAt (d + 1) k := by
  funext i
  cases i with
  | zero => simp [hoUpS, openAt]
  | succ j =>
      simp only [hoUpS, openAt]
      by_cases h1 : j < d
      · have h1' : j + 1 < d + 1 := by omega
        simp [h1, h1', hoRen]
      · by_cases h2 : j = d
        · subst h2; simp [freshAtom, hoRen, hoRenList]
        · have h1' : ¬ j + 1 < d + 1 := by omega
          have h2' : (j + 1 == d + 1) = false := by
            rw [beq_eq_false_iff_ne]; omega
          have h2b : (j == d) = false := by
            rw [beq_eq_false_iff_ne]; exact h2
          simp only [h1, h1', h2', h2b, ↓reduceIte, hoRen, TCalcSpec.Term.bvar.injEq,
            Bool.false_eq_true]
          omega

theorem openAt_zero_eq_hoBetaMap (k : Nat) :
    openAt 0 k = hoBetaMap 0 [freshAtom k] := by
  funext i; cases i <;> simp [openAt, hoBetaMap]

private theorem elab_open_fwd_aux {d' gs k t e} (he : Elab d' gs t e) :
    ∀ {d : Nat}, d' = d + 1 → k ∉ gs →
      Elab d (k :: gs) (hoSubst (openAt d k) t) e := by
  induction he with
  | @bvar d' gs' j hj =>
      intro d hd _
      subst hd
      simp only [hoSubst, openAt]
      by_cases hlt : j < d
      · simp [hlt]; exact .bvar hlt
      · have heq : j = d := by omega
        simp [heq]
        simpa [Nat.add_zero] using Elab.fv (d := d) (idxOf?_cons_eq k gs')
  | srtType => intro d _ _; exact .srtType
  | srtKind => intro d _ _; exact .srtKind
  | const hm hc =>
      intro d _ _
      simp only [hoSubst, hoSubstList, hoSubst_of_closedAtom _ hm, hoSubst_of_closedAtom _ hc]
      exact .const hm hc
  | @fv d' gs' x p hx =>
      intro d hd hk
      subst hd
      have hne : x ≠ k := fun h => hk (h ▸ idxOf?_mem hx)
      have hidx : idxOf? x (k :: gs') = some (p + 1) := by rw [idxOf?_cons_ne hne, hx]; rfl
      simp only [freshAtom, hoSubst, hoSubstList]
      have heq : d + 1 + p = d + (p + 1) := by omega
      rw [heq]; exact .fv hidx
  | @pvar d' gs' j hj =>
      intro d hd _
      subst hd
      simp only [hoSubst, hoSubstList, hoSubst_of_closedAtom _ hj]
      have heq : d + 1 + gs'.length + encTermNat j = d + (k :: gs').length + encTermNat j := by
        simp; omega
      rw [heq]; exact .pvar hj
  | app _ _ ihf ihu =>
      intro d hd hk; exact .app (ihf hd hk) (ihu hd hk)
  | pi _ _ iha ihb =>
      intro d hd hk
      simp only [hoSubst, hoSubstList, hoUpS_openAt]
      exact .pi (iha hd hk) (ihb (by omega) hk)
  | lam _ _ iha ihb =>
      intro d hd hk
      simp only [hoSubst, hoSubstList, hoUpS_openAt]
      exact .lam (iha hd hk) (ihb (by omega) hk)
  | ulam _ ihb =>
      intro d hd hk
      simp only [hoSubst, hoSubstList, hoUpS_openAt]
      exact .ulam (ihb (by omega) hk)

/-- Forward opening law: opening `.bvar d` with `k ∉ gs` keeps the exact same `LF.Term`. -/
theorem elab_open_fwd {d gs k t e} (he : Elab (d + 1) gs t e) (hk : k ∉ gs) :
    Elab d (k :: gs) (hoSubst (openAt d k) t) e :=
  elab_open_fwd_aux he rfl hk

mutual
private theorem closedAtom_aux_openAt :
    ∀ (u : TTerm) (c d k : Nat), c ≤ d →
      locallyClosed c (hoSubst (openAt d k) u) = true →
      namesOf (hoSubst (openAt d k) u) = [] →
      locallyClosed c u = true ∧ namesOf u = []
  | .bvar i, c, d, k, hcd, hlc, hnm => by
      simp only [hoSubst, openAt] at hlc hnm
      by_cases h1 : i < d
      · simp [h1, locallyClosed] at hlc ⊢; exact ⟨hlc, rfl⟩
      · by_cases h2 : i = d
        · subst h2; simp [freshAtom, namesOf, namesOfList] at hnm
        · simp [h1, h2, locallyClosed] at hlc; omega
  | .lam b, c, d, k, hcd, hlc, hnm => by
      simp only [hoSubst, hoUpS_openAt, locallyClosed, namesOf] at hlc hnm ⊢
      exact closedAtom_aux_openAt b (c + 1) (d + 1) k (by omega) hlc hnm
  | .app f args, c, d, k, hcd, hlc, hnm => by
      simp only [hoSubst, locallyClosed, namesOf] at hlc hnm ⊢
      exact closedAtom_auxList_openAt args c d k hcd hlc hnm
  | .name x, _, _, _, _, _, hnm => by simp [hoSubst, namesOf] at hnm
  | .code _, _, _, _, _, _, _ | .str _, _, _, _, _, _, _
  | .var _, _, _, _, _, _, _ | .loc _, _, _, _, _, _, _
  | .fresh _, _, _, _, _, _, _ => ⟨rfl, rfl⟩

private theorem closedAtom_auxList_openAt :
    ∀ (us : List TTerm) (c d k : Nat), c ≤ d →
      locallyClosedList c (hoSubstList (openAt d k) us) = true →
      namesOfList (hoSubstList (openAt d k) us) = [] →
      locallyClosedList c us = true ∧ namesOfList us = []
  | [], _, _, _, _, _, _ => ⟨rfl, rfl⟩
  | u :: us, c, d, k, hcd, hlc, hnm => by
      simp only [hoSubstList, locallyClosedList, Bool.and_eq_true, namesOfList,
        List.append_eq_nil_iff] at hlc hnm ⊢
      have h1 := closedAtom_aux_openAt u c d k hcd hlc.1 hnm.1
      have h2 := closedAtom_auxList_openAt us c d k hcd hlc.2 hnm.2
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
end

theorem closedAtom_of_hoSubst_openAt {u : TTerm} {d k : Nat}
    (h : closedAtom (hoSubst (openAt d k) u) = true) : closedAtom u = true := by
  simp only [closedAtom, Bool.and_eq_true, list_isEmpty_eq_true_iff] at h ⊢
  exact closedAtom_aux_openAt u 0 d k (Nat.zero_le d) h.1 h.2

/-- Backward opening law: closing a fresh name `k ∉ namesOf t` back into `.bvar d` keeps the
    exact same `LF.Term`. -/
private theorem openAt_ne_app_of_ne {d k i : Nat} {s : String} {args : List TTerm}
    (hne : s ≠ "fv") (h : TCalcSpec.Term.app s args = openAt d k i) : False := by
  unfold openAt at h
  split at h
  · cases h
  · split at h
    · exact str_ne_app h hne
    · cases h

private theorem openAt_ne_lam {d k i : Nat} {b : TTerm}
    (h : TCalcSpec.Term.lam b = openAt d k i) : False := by
  unfold openAt at h
  split at h
  · cases h
  · split at h <;> cases h

private theorem openAt_ne_name {d k i x : Nat}
    (h : TCalcSpec.Term.name x = openAt d k i) : False := by
  unfold openAt at h
  split at h
  · cases h
  · split at h <;> cases h

private theorem elab_open_bwd_aux {d : Nat} {gs' : List Nat} {u : TTerm} {e : LF.Term}
    (he : Elab d gs' u e) :
    ∀ {gs : List Nat} {k : Nat} {t : TTerm},
      gs' = k :: gs → u = hoSubst (openAt d k) t → k ∉ namesOf t → Elab (d + 1) gs t e := by
  induction he with
  | @bvar d' gs' j hj =>
      intro gs k t _ hu _
      cases t with
      | bvar i =>
          simp only [hoSubst, openAt] at hu
          by_cases h1 : i < d'
          · simp [h1] at hu; cases hu; exact .bvar (by omega)
          · by_cases h2 : i = d'
            · subst h2; simp [freshAtom] at hu
            · simp [h1, h2] at hu; cases hu; omega
      | _ => cases hu
  | srtType =>
      intro gs k t _ hu _
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons a as =>
              cases as with
              | cons _ _ => exact absurd (List.cons.inj ha).2 (by simp [hoSubstList])
              | nil =>
                  have ha1 := (List.cons.inj ha).1
                  cases a with
                  | bvar i => exact (openAt_ne_app_of_ne (by decide) ha1).elim
                  | app sn sa =>
                      obtain ⟨rfl, hsa⟩ := TCalcSpec.Term.app.inj ha1
                      cases sa with
                      | nil => exact .srtType
                      | cons _ _ => cases hsa
                  | _ => simp [hoSubst] at ha1
      | _ => cases hu
  | srtKind =>
      intro gs k t _ hu _
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons a as =>
              cases as with
              | cons _ _ => exact absurd (List.cons.inj ha).2 (by simp [hoSubstList])
              | nil =>
                  have ha1 := (List.cons.inj ha).1
                  cases a with
                  | bvar i => exact (openAt_ne_app_of_ne (by decide) ha1).elim
                  | app sn sa =>
                      obtain ⟨rfl, hsa⟩ := TCalcSpec.Term.app.inj ha1
                      cases sa with
                      | nil => exact .srtKind
                      | cons _ _ => cases hsa
                  | _ => simp [hoSubst] at ha1
      | _ => cases hu
  | @const d' gs' m c hm hc =>
      intro gs k t _ hu _
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons m₀ r₁ =>
              cases r₁ with
              | nil => cases ha
              | cons c₀ r₂ =>
                  cases r₂ with
                  | cons _ _ =>
                      exact absurd (List.cons.inj (List.cons.inj ha).2).2 (by simp [hoSubstList])
                  | nil =>
                      simp only [hoSubstList, List.cons.injEq, and_true] at ha
                      obtain ⟨rfl, rfl⟩ := ha
                      have hm0 := closedAtom_of_hoSubst_openAt hm
                      have hc0 := closedAtom_of_hoSubst_openAt hc
                      rw [hoSubst_of_closedAtom _ hm0, hoSubst_of_closedAtom _ hc0]
                      exact .const hm0 hc0
      | _ => cases hu
  | @fv d' gs' x p hp =>
      intro gs k t hgs hu hnk
      subst hgs
      cases t with
      | bvar i =>
          simp only [hoSubst, openAt] at hu
          by_cases h1 : i < d'
          · simp [h1] at hu; cases hu
          · by_cases h2 : i = d'
            · subst h2; simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true] at hu
              have hlv := (List.cons.inj (TCalcSpec.Term.app.inj hu).2).1
              have hnm := (List.cons.inj (TCalcSpec.Term.app.inj hlv).2).1
              cases hnm
              rw [idxOf?_cons_eq] at hp; cases hp
              simpa [Nat.add_zero] using Elab.bvar (d := i + 1) (gs := gs) (by omega)
            · simp [h1, h2] at hu; cases hu
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons a r₁ =>
              cases r₁ with
              | cons _ _ => exact absurd (List.cons.inj ha).2 (by simp [hoSubstList])
              | nil =>
                  have ha1 := (List.cons.inj ha).1
                  cases a with
                  | bvar i => exact (openAt_ne_app_of_ne (by decide) ha1).elim
                  | app sn sa =>
                      obtain ⟨rfl, hsa⟩ := TCalcSpec.Term.app.inj ha1
                      cases sa with
                      | nil => cases hsa
                      | cons b r₂ =>
                          cases r₂ with
                          | cons _ _ => exact absurd (List.cons.inj hsa).2 (by simp [hoSubstList])
                          | nil =>
                              have hb1 := (List.cons.inj hsa).1
                              cases b with
                              | bvar i => exact (openAt_ne_name hb1).elim
                              | name y =>
                                  cases hb1
                                  have hne : x ≠ k := fun h => hnk (by subst h; simp [namesOf, namesOfList])
                                  rw [idxOf?_cons_ne hne, Option.map_eq_some_iff] at hp
                                  obtain ⟨q, hq, rfl⟩ := hp
                                  have heq : d' + (q + 1) = d' + 1 + q := by omega
                                  rw [heq]; exact .fv hq
                              | _ => simp [hoSubst] at hb1
                  | _ => simp [hoSubst] at ha1
      | _ => cases hu
  | @pvar d' gs' j hj =>
      intro gs k t hgs hu _
      subst hgs
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons j₀ r₁ =>
              cases r₁ with
              | cons _ _ => exact absurd (List.cons.inj ha).2 (by simp [hoSubstList])
              | nil =>
                  have hj1 := (List.cons.inj ha).1
                  subst hj1
                  have hj0 := closedAtom_of_hoSubst_openAt hj
                  rw [hoSubst_of_closedAtom _ hj0]
                  have heq : d' + (k :: gs).length + encTermNat j₀ =
                      d' + 1 + gs.length + encTermNat j₀ := by simp; omega
                  rw [heq]; exact .pvar hj0
      | _ => cases hu
  | app _ _ ihf ihu =>
      intro gs k t hgs hu hnk
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons f₀ r₁ =>
              cases r₁ with
              | nil => cases ha
              | cons u₀ r₂ =>
                  cases r₂ with
                  | cons _ _ =>
                      exact absurd (List.cons.inj (List.cons.inj ha).2).2 (by simp [hoSubstList])
                  | nil =>
                      simp only [hoSubstList, List.cons.injEq, and_true] at ha
                      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or] at hnk
                      exact .app (ihf hgs ha.1 hnk.1) (ihu hgs ha.2 hnk.2)
      | _ => cases hu
  | pi _ _ iha ihb =>
      intro gs k t hgs hu hnk
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons a₀ r₁ =>
              cases r₁ with
              | nil => cases ha
              | cons b₀ r₂ =>
                  cases r₂ with
                  | cons _ _ =>
                      exact absurd (List.cons.inj (List.cons.inj ha).2).2 (by simp [hoSubstList])
                  | nil =>
                      simp only [hoSubstList, List.cons.injEq, and_true] at ha
                      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or] at hnk
                      cases b₀ with
                      | lam bb =>
                          simp only [hoSubst, hoUpS_openAt] at ha
                          exact .pi (iha hgs ha.1 hnk.1) (ihb hgs (TCalcSpec.Term.lam.inj ha.2) hnk.2)
                      | bvar i => exact (openAt_ne_lam ha.2).elim
                      | _ => simp [hoSubst] at ha
      | _ => cases hu
  | lam _ _ iha ihb =>
      intro gs k t hgs hu hnk
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons a₀ r₁ =>
              cases r₁ with
              | nil => cases ha
              | cons b₀ r₂ =>
                  cases r₂ with
                  | cons _ _ =>
                      exact absurd (List.cons.inj (List.cons.inj ha).2).2 (by simp [hoSubstList])
                  | nil =>
                      simp only [hoSubstList, List.cons.injEq, and_true] at ha
                      simp only [namesOf, namesOfList, List.append_nil, List.mem_append, not_or] at hnk
                      cases b₀ with
                      | lam bb =>
                          simp only [hoSubst, hoUpS_openAt] at ha
                          exact .lam (iha hgs ha.1 hnk.1) (ihb hgs (TCalcSpec.Term.lam.inj ha.2) hnk.2)
                      | bvar i => exact (openAt_ne_lam ha.2).elim
                      | _ => simp [hoSubst] at ha
      | _ => cases hu
  | ulam _ ihb =>
      intro gs k t hgs hu hnk
      cases t with
      | bvar i => exact (openAt_ne_app_of_ne (by decide) hu).elim
      | app s args =>
          obtain ⟨rfl, ha⟩ := TCalcSpec.Term.app.inj hu
          cases args with
          | nil => cases ha
          | cons b₀ r₁ =>
              cases r₁ with
              | cons _ _ => exact absurd (List.cons.inj ha).2 (by simp [hoSubstList])
              | nil =>
                  have hb1 := (List.cons.inj ha).1
                  simp only [namesOf, namesOfList, List.append_nil] at hnk
                  cases b₀ with
                  | lam bb =>
                      simp only [hoSubst, hoUpS_openAt] at hb1
                      exact .ulam (ihb hgs (TCalcSpec.Term.lam.inj hb1) hnk)
                  | bvar i => exact (openAt_ne_lam hb1).elim
                  | _ => simp [hoSubst] at hb1
      | _ => cases hu

theorem elab_open_bwd {t : TTerm} {d : Nat} {gs : List Nat} {k : Nat} {e : LF.Term}
    (hnk : k ∉ namesOf t) (he : Elab d (k :: gs) (hoSubst (openAt d k) t) e) :
    Elab (d + 1) gs t e :=
  elab_open_bwd_aux he rfl rfl hnk

theorem elab_open_zero_iff {gs k t e} (hkg : k ∉ gs) (hkt : k ∉ namesOf t) :
    Elab 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) t) e ↔ Elab 1 gs t e := by
  rw [← openAt_zero_eq_hoBetaMap]
  exact ⟨elab_open_bwd hkt, fun h => elab_open_fwd h hkg⟩

theorem noULam_of_elab_open {d gs k t e} (he : Elab (d + 1) gs t e)
    (hnu : noULam (hoSubst (openAt d k) t) = true) : noULam t = true := by
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      noULam (hoSubst (openAt d k) t) = true → noULam t = true := by
    intro d' gs t e hel
    induction hel with
    | bvar _ | srtType | srtKind | const _ _ | fv _ | pvar _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h
        simp only [hoSubst, hoSubstList, noULam, Bool.and_eq_true] at h ⊢
        exact ⟨ihf d hd h.1, ihu d hd h.2⟩
    | pi _ _ iha ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, noULam, Bool.and_eq_true] at h ⊢
        exact ⟨iha d hd h.1, ihb (d + 1) (by omega) h.2⟩
    | lam _ _ iha ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, noULam, Bool.and_eq_true] at h ⊢
        exact ⟨iha d hd h.1, ihb (d + 1) (by omega) h.2⟩
    | ulam _ => intro d _ h; simp [hoSubst, noULam] at h
  exact go he d rfl hnu

theorem noULam_elab_open_fwd {d gs k t e} (he : Elab (d + 1) gs t e)
    (hnu : noULam t = true) : noULam (hoSubst (openAt d k) t) = true := by
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      noULam t = true → noULam (hoSubst (openAt d k) t) = true := by
    intro d' gs t e hel
    induction hel with
    | @bvar _ _ i _ =>
        intro d _ _
        simp only [hoSubst, openAt]
        split
        · rfl
        · split <;> rfl
    | srtType | srtKind | const _ _ | fv _ | pvar _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, noULam, ihf d hd h.1, ihu d hd h.2]
    | pi _ _ iha ihb =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_openAt, noULam, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | lam _ _ iha ihb =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_openAt, noULam, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | ulam _ => intro _ _ h; simp [noULam] at h
  exact go he d rfl hnu

theorem noPVar_of_elab_open {d gs k t e} (he : Elab (d + 1) gs t e)
    (hnp : noPVar (hoSubst (openAt d k) t) = true) : noPVar t = true := by
  have go : ∀ {d' gs t e}, Elab d' gs t e → ∀ d, d' = d + 1 →
      noPVar (hoSubst (openAt d k) t) = true → noPVar t = true := by
    intro d' gs t e hel
    induction hel with
    | bvar _ | srtType | srtKind | const _ _ | fv _ => intros; rfl
    | pvar _ => intro _ _ h; simp [hoSubst, noPVar] at h
    | app _ _ ihf ihu =>
        intro d hd h
        simp only [hoSubst, hoSubstList, noPVar, Bool.and_eq_true] at h ⊢
        exact ⟨ihf d hd h.1, ihu d hd h.2⟩
    | pi _ _ iha ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, noPVar, Bool.and_eq_true] at h ⊢
        exact ⟨iha d hd h.1, ihb (d + 1) (by omega) h.2⟩
    | lam _ _ iha ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, noPVar, Bool.and_eq_true] at h ⊢
        exact ⟨iha d hd h.1, ihb (d + 1) (by omega) h.2⟩
    | ulam _ ihb =>
        intro d hd h
        simp only [hoSubst, hoSubstList, hoUpS_openAt, noPVar] at h ⊢
        exact ihb (d + 1) (by omega) h
  exact go he d rfl hnp

theorem toLFTerm?_open_zero_iff {gs k t e} (hkg : k ∉ gs) (hkt : k ∉ namesOf t) :
    toLFTerm? 0 (k :: gs) (hoSubst (hoBetaMap 0 [freshAtom k]) t) = some e ↔
      toLFTerm? 1 gs t = some e := by
  constructor
  · intro h
    have hel : Elab 1 gs t e := (elab_open_zero_iff hkg hkt).mp (elab_of_toLFTerm? h)
    have hnu := toLFTerm?_noULam h
    rw [← openAt_zero_eq_hoBetaMap] at hnu
    exact toLFTerm?_of_elab_noULam hel (noULam_of_elab_open hel hnu)
  · intro h
    have hel := elab_of_toLFTerm? h
    have hnu := noULam_elab_open_fwd (k := k) hel (toLFTerm?_noULam h)
    rw [openAt_zero_eq_hoBetaMap] at hnu
    exact toLFTerm?_of_elab_noULam ((elab_open_zero_iff hkg hkt).mpr hel) hnu

/-- Substitution map replacing `.bvar d` with `hoRen (· + d) u` and shifting `i > d` down by `1`. -/
def substAt (d : Nat) (u : TTerm) (i : Nat) : TTerm :=
  if i < d then .bvar i else if i == d then hoRen (· + d) u else .bvar (i - 1)

theorem hoUpS_substAt (d : Nat) (u : TTerm) : hoUpS (substAt d u) = substAt (d + 1) u := by
  funext i
  cases i with
  | zero => simp [hoUpS, substAt]
  | succ j =>
      simp only [hoUpS, substAt]
      by_cases h1 : j < d
      · have h1' : j + 1 < d + 1 := by omega
        simp [h1, h1', hoRen]
      · by_cases h2 : j = d
        · subst h2
          simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true, hoRen_comp]
          rfl
        · have h1' : ¬ j + 1 < d + 1 := by omega
          have h2' : (j + 1 == d + 1) = false := by
            rw [beq_eq_false_iff_ne]; omega
          have h2b : (j == d) = false := by
            rw [beq_eq_false_iff_ne]; exact h2
          simp only [h1, h1', h2', h2b, ↓reduceIte, hoRen, TCalcSpec.Term.bvar.injEq,
            Bool.false_eq_true]
          omega

theorem substAt_zero_eq_hoBetaMap (u : TTerm) : substAt 0 u = hoBetaMap 0 [u] := by
  funext i
  cases i with
  | zero => simpa [substAt, hoBetaMap] using hoRen_id u
  | succ j => simp [substAt, hoBetaMap]

private theorem elab_substAt_aux {d' gs t eb} (hb : Elab d' gs t eb) :
    ∀ {d : Nat} {u : TTerm} {eu : LF.Term}, d' = d + 1 → Elab 0 gs u eu →
      Elab d gs (hoSubst (substAt d u) t) (subst d (lift d 0 eu) eb) := by
  induction hb with
  | @bvar d' gs' j hj =>
      intro d u eu hd hu
      subst hd
      simp only [hoSubst, substAt, subst]
      by_cases hlt : j < d
      · have hne : j ≠ d := by omega
        have hng : ¬ d < j := by omega
        simp [hlt, hne, hng]; exact .bvar hlt
      · have heq : j = d := by omega
        subst heq
        simp only [lt_self_iff_false, ↓reduceIte, beq_self_eq_true]
        have hren : hoRen (· + j) u = u :=
          hoRen_of_locallyClosed _ (fun _ hi => by omega) (elab_locallyClosed hu)
        rw [hren]
        exact hu.lift_zero_depth
  | srtType => intro _ _ _ _ _; exact .srtType
  | srtKind => intro _ _ _ _ _; exact .srtKind
  | const hm hc =>
      intro _ _ _ _ _
      simp only [hoSubst, hoSubstList, hoSubst_of_closedAtom _ hm, hoSubst_of_closedAtom _ hc, subst]
      exact .const hm hc
  | @fv d' gs' x p hx =>
      intro d u eu hd _
      subst hd
      have hne : d + 1 + p ≠ d := by omega
      have hgt : d < d + 1 + p := by omega
      simp only [freshAtom, hoSubst, hoSubstList, subst, hne, hgt, ↓reduceIte]
      have heq : d + 1 + p - 1 = d + p := by omega
      rw [heq]; exact .fv hx
  | @pvar d' gs' j hj =>
      intro d u eu hd _
      subst hd
      have hne : d + 1 + gs'.length + encTermNat j ≠ d := by omega
      have hgt : d < d + 1 + gs'.length + encTermNat j := by omega
      simp only [hoSubst, hoSubstList, hoSubst_of_closedAtom _ hj, subst, hne, hgt, ↓reduceIte]
      have heq : d + 1 + gs'.length + encTermNat j - 1 = d + gs'.length + encTermNat j := by omega
      rw [heq]; exact .pvar hj
  | app _ _ ihf ihu =>
      intro d u eu hd hu; exact .app (ihf hd hu) (ihu hd hu)
  | pi _ _ iha ihb =>
      intro d u eu hd hu
      simp only [hoSubst, hoSubstList, hoUpS_substAt, subst]
      have hl : lift 1 0 (lift d 0 eu) = lift (d + 1) 0 eu := by
        rw [lift_lift_same]; congr 1; omega
      rw [hl]
      exact .pi (iha hd hu) (ihb (by omega) hu)
  | lam _ _ iha ihb =>
      intro d u eu hd hu
      simp only [hoSubst, hoSubstList, hoUpS_substAt, subst]
      have hl : lift 1 0 (lift d 0 eu) = lift (d + 1) 0 eu := by
        rw [lift_lift_same]; congr 1; omega
      rw [hl]
      exact .lam (iha hd hu) (ihb (by omega) hu)
  | ulam _ ihb =>
      intro d u eu hd hu
      simp only [hoSubst, hoSubstList, hoUpS_substAt, subst]
      have hl : lift 1 0 (lift d 0 eu) = lift (d + 1) 0 eu := by
        rw [lift_lift_same]; congr 1; omega
      rw [hl]
      exact .ulam (ihb (by omega) hu)

theorem elab_subst0 {gs b u eb eu} (hb : Elab 1 gs b eb) (hu : Elab 0 gs u eu) :
    Elab 0 gs (hoSubst (hoBetaMap 0 [u]) b) (subst0 eu eb) := by
  rw [← substAt_zero_eq_hoBetaMap]
  simpa [subst0, lift_zero] using elab_substAt_aux hb rfl hu

theorem noULam_elab_substAt {d gs t eb u} (he : Elab (d + 1) gs t eb)
    (ht : noULam t = true) (hu : noULam u = true) (hulc : locallyClosed 0 u = true) :
    noULam (hoSubst (substAt d u) t) = true := by
  have go : ∀ {d' gs t eb}, Elab d' gs t eb → ∀ d, d' = d + 1 →
      noULam t = true → noULam (hoSubst (substAt d u) t) = true := by
    intro d' gs t eb hel
    induction hel with
    | @bvar _ _ i _ =>
        intro d _ _
        simp only [hoSubst, substAt]
        by_cases h1 : i < d
        · simp [h1, noULam]
        · by_cases h2 : i = d
          · subst h2; simp [hoRen_of_locallyClosed _ (fun _ hi => by omega) hulc, hu]
          · simp [h1, h2, noULam]
    | srtType | srtKind | const _ _ | fv _ | pvar _ => intros; rfl
    | app _ _ ihf ihu =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, noULam, ihf d hd h.1, ihu d hd h.2]
    | pi _ _ iha ihb =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_substAt, noULam, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | lam _ _ iha ihb =>
        intro d hd h
        simp only [noULam, Bool.and_eq_true] at h
        simp [hoSubst, hoSubstList, hoUpS_substAt, noULam, iha d hd h.1, ihb (d + 1) (by omega) h.2]
    | ulam _ => intro _ _ h; simp [noULam] at h
  exact go he d rfl ht

theorem toLFTerm?_subst0 {gs b u eb eu}
    (hb : toLFTerm? 1 gs b = some eb) (hu : toLFTerm? 0 gs u = some eu) :
    toLFTerm? 0 gs (hoSubst (hoBetaMap 0 [u]) b) = some (subst0 eu eb) := by
  have hel := elab_subst0 (elab_of_toLFTerm? hb) (elab_of_toLFTerm? hu)
  have hnu : noULam (hoSubst (hoBetaMap 0 [u]) b) = true := by
    rw [← substAt_zero_eq_hoBetaMap]
    exact noULam_elab_substAt (elab_of_toLFTerm? hb) (toLFTerm?_noULam hb) (toLFTerm?_noULam hu)
      (elab_locallyClosed (elab_of_toLFTerm? hu))
  exact toLFTerm?_of_elab_noULam hel hnu

/-! ## Application spine helpers -/

/-- Left-associated application spine `f u₁ u₂ ... uₙ`. -/
def mkAppSpine (h : LF.Term) : List LF.Term → LF.Term
  | [] => h
  | u :: us => mkAppSpine (.app h u) us

@[simp] theorem mkAppSpine_nil (h : LF.Term) : mkAppSpine h [] = h := rfl
@[simp] theorem mkAppSpine_cons (h u : LF.Term) (us : List LF.Term) :
    mkAppSpine h (u :: us) = mkAppSpine (.app h u) us := rfl

theorem mkAppSpine_append (h : LF.Term) (xs ys : List LF.Term) :
    mkAppSpine h (xs ++ ys) = mkAppSpine (mkAppSpine h xs) ys := by
  induction xs generalizing h with
  | nil => rfl
  | cons x xs ih => exact ih (.app h x)

theorem headConst_mkAppSpine (h : LF.Term) (us : List LF.Term) :
    headConst (mkAppSpine h us) = headConst h := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [headConst] using ih (.app h u)

theorem instantiate_mkAppSpine (σ : Nat → LF.Term) (d : Nat) (h : LF.Term) (us : List LF.Term) :
    instantiate σ d (mkAppSpine h us) =
      mkAppSpine (instantiate σ d h) (us.map (instantiate σ d)) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [instantiate] using ih (.app h u)

theorem lift_mkAppSpine (d c : Nat) (h : LF.Term) (us : List LF.Term) :
    lift d c (mkAppSpine h us) = mkAppSpine (lift d c h) (us.map (lift d c)) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [lift] using ih (.app h u)

theorem reduces_mkAppSpine {θ : Theory} {h₁ h₂ : LF.Term} {xs ys : List LF.Term}
    (hh : Reduces θ h₁ h₂) (hxy : List.Forall₂ (Reduces θ) xs ys) :
    Reduces θ (mkAppSpine h₁ xs) (mkAppSpine h₂ ys) := by
  induction hxy generalizing h₁ h₂ with
  | nil => exact hh
  | cons hx _ ih => exact ih (Reduces.app hh hx)

theorem conv_mkAppSpine {θ : Theory} {h₁ h₂ : LF.Term} {xs ys : List LF.Term}
    (hh : Conv θ h₁ h₂) (hxy : List.Forall₂ (Conv θ) xs ys) :
    Conv θ (mkAppSpine h₁ xs) (mkAppSpine h₂ ys) := by
  induction hxy generalizing h₁ h₂ with
  | nil => exact hh
  | cons hx _ ih => exact ih (Conv.app hh hx)

theorem algebraic_mkAppSpine {h : LF.Term} {us : List LF.Term}
    (hh : algebraic true h = true) (hus : ∀ u ∈ us, algebraic false u = true) :
    algebraic true (mkAppSpine h us) = true := by
  induction us generalizing h with
  | nil => exact hh
  | cons u us ih =>
      apply ih
      · simp [algebraic, hh, hus u List.mem_cons_self]
      · intro v hv; exact hus v (List.mem_cons_of_mem _ hv)

theorem mkAppSpine_app_last (h : LF.Term) (xs : List LF.Term) (x : LF.Term) :
    mkAppSpine h (xs ++ [x]) = .app (mkAppSpine h xs) x := by
  rw [mkAppSpine_append]; rfl

theorem mkAppSpine_inj_length {h₁ h₂ : LF.Term} {xs ys : List LF.Term}
    (hlen : xs.length = ys.length) (heq : mkAppSpine h₁ xs = mkAppSpine h₂ ys) :
    h₁ = h₂ ∧ xs = ys := by
  induction xs using List.reverseRecOn generalizing ys with
  | nil =>
      cases ys with
      | nil => exact ⟨heq, rfl⟩
      | cons _ _ => simp at hlen
  | append_singleton xs x ih =>
      induction ys using List.reverseRecOn with
      | nil => simp at hlen
      | append_singleton ys y _ =>
          simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hlen
          rw [mkAppSpine_app_last, mkAppSpine_app_last] at heq
          obtain ⟨hf, ha⟩ := LF.Term.app.inj heq
          obtain ⟨hh, hxs⟩ := ih hlen hf
          exact ⟨hh, by rw [hxs, ha]⟩

/-! ## Multi-arity cancellation `CancellableN` -/

/-- Multi-arity injectivity/cancellation capability of a constant `c` at arity `n`.
    Coincides with `DeduktiScopedObligations.Cancellable θ c` when `n = 1`. -/
def CancellableN (θ : Theory) (c : String) (n : Nat) : Prop :=
  ∀ xs ys : List LF.Term, xs.length = n → ys.length = n →
    Conv θ (mkAppSpine (.con c) xs) (mkAppSpine (.con c) ys) →
    List.Forall₂ (Conv θ) xs ys

theorem cancellableN_zero (θ : Theory) (c : String) : CancellableN θ c 0 := by
  intro xs ys hx hy _
  cases xs <;> cases ys <;> simp_all

theorem cancellableN_one_iff_cancellable (θ : Theory) (c : String) :
    CancellableN θ c 1 ↔ Cancellable θ c := by
  constructor
  · intro h x y heq
    have := h [x] [y] rfl rfl heq
    cases this with | cons hxy _ => exact hxy
  · intro h xs ys hx hy heq
    match xs, ys, hx, hy with
    | [x], [y], _, _ => exact .cons (h x y heq) .nil

private theorem forall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons hx _ ih => exact .cons hx ih

/-- Every undefined (static) constant is cancellable at every arity under confluence and
    headedness, discharging `so/inj-eq` via iterated `DeduktiScopedObligations.static_app_ports`. -/
theorem static_cancellableN {θ : Theory} (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    {c : String} (hstatic : ¬ θ.Defines c) (n : Nat) : CancellableN θ c n := by
  induction n with
  | zero => exact cancellableN_zero θ c
  | succ k ih =>
      intro xs ys hx hy hconv
      induction xs using List.reverseRecOn with
      | nil => simp at hx
      | append_singleton xs' x _ =>
          induction ys using List.reverseRecOn with
          | nil => simp at hy
          | append_singleton ys' y _ =>
              simp only [List.length_append, List.length_singleton, Nat.add_right_cancel_iff] at hx hy
              rw [mkAppSpine_app_last, mkAppSpine_app_last] at hconv
              have hports := static_app_ports hcr hhead hstatic
                (headConst_mkAppSpine (.con c) xs') (headConst_mkAppSpine (.con c) ys') hconv
              exact forall2_append (ih xs' ys' hx hy hports.1) (.cons hports.2 .nil)

/-! ## `LF` instantiation, substitution, and congruence laws -/

theorem instantiate_lift_le (σ : Nat → LF.Term) :
    ∀ (w : LF.Term) (m c k : Nat), c ≤ k →
      instantiate σ (m + k) (lift m c w) = lift m c (instantiate σ k w)
  | .var j, m, c, k, hck => by
      by_cases hjc : j < c
      · have h1 : j < k := by omega
        have h2 : j < m + k := by omega
        simp [lift, instantiate, hjc, h1, h2]
      · by_cases hjk : j < k
        · have h2 : j + m < m + k := by omega
          simp [lift, instantiate, hjc, hjk, h2]
        · have h2 : ¬ j + m < m + k := by omega
          simp only [lift, instantiate, hjc, hjk, h2, ↓reduceIte]
          have hsub : j + m - (m + k) = j - k := by omega
          rw [hsub]
          have hm := lift_lift_merge (σ (j - k)) m k c 0 hck
          simpa [Nat.add_zero] using hm.symm
  | .srt _, _, _, _, _ | .con _, _, _, _, _ => rfl
  | .app f x, m, c, k, hck => by
      simp [lift, instantiate, instantiate_lift_le σ f m c k hck,
        instantiate_lift_le σ x m c k hck]
  | .pi a b, m, c, k, hck => by
      simp only [lift, instantiate, instantiate_lift_le σ a m c k hck]
      congr 1
      have heq : m + k + 1 = m + (k + 1) := by omega
      rw [heq]; exact instantiate_lift_le σ b m (c + 1) (k + 1) (by omega)
  | .lam a b, m, c, k, hck => by
      simp only [lift, instantiate, instantiate_lift_le σ a m c k hck]
      congr 1
      have heq : m + k + 1 = m + (k + 1) := by omega
      rw [heq]; exact instantiate_lift_le σ b m (c + 1) (k + 1) (by omega)

theorem instantiate_lift_ge (σ : Nat → LF.Term) (t : LF.Term) (d k : Nat) :
    instantiate σ (d + k) (lift d k t) = lift d k (instantiate σ k t) :=
  instantiate_lift_le σ t d k k (Nat.le_refl k)

theorem instantiate_subst_below (σ : Nat → LF.Term) :
    ∀ (t : LF.Term) (j d : Nat) (u : LF.Term), j ≤ d →
      instantiate σ d (subst j u t) =
        subst j (instantiate σ d u) (instantiate σ (d + 1) t)
  | .var i, j, d, u, hjd => by
      by_cases hij : i = j
      · subst hij
        have hlt : i < d + 1 := by omega
        simp [subst, instantiate, hlt]
      · by_cases hgt : j < i
        · by_cases hi : i < d + 1
          · have hi' : i - 1 < d := by omega
            simp [subst, instantiate, hij, hgt, hi, hi']
          · have hi' : ¬ i - 1 < d := by omega
            simp only [subst, instantiate, hij, hgt, hi, hi', ↓reduceIte]
            have hsub : i - 1 - d = i - (d + 1) := by omega
            rw [hsub]
            have h1 : lift (d + 1) 0 (σ (i - (d + 1))) = lift 1 j (lift d 0 (σ (i - (d + 1)))) := by
              have hm := lift_lift_merge (σ (i - (d + 1))) 1 d j 0 hjd
              simpa [Nat.add_zero, Nat.add_comm] using hm.symm
            rw [h1, subst_lift_cancel]
        · have hlt1 : i < d := by omega
          have hlt2 : i < d + 1 := by omega
          simp [subst, instantiate, hij, hgt, hlt1, hlt2]
  | .srt _, _, _, _, _ => rfl
  | .con _, _, _, _, _ => rfl
  | .app f a, j, d, u, hjd => by
      simp [subst, instantiate, instantiate_subst_below σ f j d u hjd,
        instantiate_subst_below σ a j d u hjd]
  | .pi a b, j, d, u, hjd => by
      simp only [subst, instantiate, instantiate_subst_below σ a j d u hjd]
      congr 1
      rw [instantiate_subst_below σ b (j + 1) (d + 1) (lift 1 0 u) (by omega)]
      congr 1
      simpa [Nat.add_comm] using instantiate_lift_le σ u 1 0 d (Nat.zero_le d)
  | .lam a b, j, d, u, hjd => by
      simp only [subst, instantiate, instantiate_subst_below σ a j d u hjd]
      congr 1
      rw [instantiate_subst_below σ b (j + 1) (d + 1) (lift 1 0 u) (by omega)]
      congr 1
      simpa [Nat.add_comm] using instantiate_lift_le σ u 1 0 d (Nat.zero_le d)

theorem instantiate_subst0 (σ : Nat → LF.Term) (d : Nat) (u b : LF.Term) :
    instantiate σ d (subst0 u b) = subst0 (instantiate σ d u) (instantiate σ (d + 1) b) :=
  instantiate_subst_below σ b 0 d u (Nat.zero_le d)

theorem instantiate_comp (σ τ : Nat → LF.Term) :
    ∀ (t : LF.Term) (d : Nat),
      instantiate σ d (instantiate τ d t) = instantiate (fun k => inst σ (τ k)) d t
  | .var i, d => by
      by_cases hi : i < d
      · simp [instantiate, hi]
      · simp only [instantiate, hi, ↓reduceIte]
        simpa [inst] using instantiate_lift_ge σ (τ (i - d)) d 0
  | .srt _, _ => rfl
  | .con _, _ => rfl
  | .app f u, d => by
      simp [instantiate, instantiate_comp σ τ f d, instantiate_comp σ τ u d]
  | .pi a b, d => by
      simp [instantiate, instantiate_comp σ τ a d, instantiate_comp σ τ b (d + 1)]
  | .lam a b, d => by
      simp [instantiate, instantiate_comp σ τ a d, instantiate_comp σ τ b (d + 1)]

theorem instantiate_inst_above (σ τ : Nat → LF.Term) (d : Nat) (t : LF.Term) :
    instantiate σ d (inst τ t) = inst (fun k => instantiate σ d (τ k)) t := by
  have go : ∀ (u : LF.Term) (c : Nat),
      instantiate σ (c + d) (instantiate τ c u) =
        instantiate (fun k => instantiate σ d (τ k)) c u := by
    intro u
    induction u with
    | var i =>
        intro c
        by_cases hi : i < c
        · have hi' : i < c + d := by omega
          simp [instantiate, hi, hi']
        · simp only [instantiate, hi, ↓reduceIte]
          exact instantiate_lift_le σ (τ (i - c)) c 0 d (Nat.zero_le d)
    | srt _ => intro _; rfl
    | con _ => intro _; rfl
    | app f a ihf iha => intro c; simp [instantiate, ihf c, iha c]
    | pi a b iha ihb =>
        intro c
        simp only [instantiate, iha c]
        congr 1; simpa [Nat.add_right_comm] using ihb (c + 1)
    | lam a b iha ihb =>
        intro c
        simp only [instantiate, iha c]
        congr 1; simpa [Nat.add_right_comm] using ihb (c + 1)
  simpa [inst] using go t 0

/-- Stage-restricted one-step reduction: allows beta, delta, and only rules satisfying `P`. -/
inductive RootStepSub (θ : Theory) (P : RewriteRule → Prop) : LF.Term → LF.Term → Prop where
  | beta (dom body arg : LF.Term) :
      RootStepSub θ P (.app (.lam dom body) arg) (subst0 arg body)
  | delta {name : String} {body : LF.Term} :
      θ.body name = some body → RootStepSub θ P (.con name) body
  | rule {r : RewriteRule} (σ : Nat → LF.Term) :
      θ.rule r → P r → RootStepSub θ P (inst σ r.lhs) (inst σ r.rhs)

inductive StepSub (θ : Theory) (P : RewriteRule → Prop) : LF.Term → LF.Term → Prop where
  | inContext (ctx : Context) {s t : LF.Term} :
      RootStepSub θ P s t → StepSub θ P (ctx.plug s) (ctx.plug t)

abbrev ReducesSub (θ : Theory) (P : RewriteRule → Prop) : LF.Term → LF.Term → Prop :=
  Relation.ReflTransGen (StepSub θ P)

theorem RootStepSub.toRootStep {θ P s t} (h : RootStepSub θ P s t) : RootStep θ s t := by
  cases h with
  | beta d b a => exact .beta d b a
  | delta hd => exact .delta hd
  | rule σ hr _ => exact .rule σ hr

theorem StepSub.toStep {θ P s t} (h : StepSub θ P s t) : Step θ s t := by
  cases h with | inContext c r => exact .inContext c r.toRootStep

theorem ReducesSub.toReduces {θ P s t} (h : ReducesSub θ P s t) : Reduces θ s t := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail st.toStep

theorem StepSub.plug {θ P s t} (ctx : Context) (h : StepSub θ P s t) :
    StepSub θ P (ctx.plug s) (ctx.plug t) := by
  cases h with
  | inContext inner r =>
      rw [← Context.plug_comp, ← Context.plug_comp]
      exact .inContext (ctx.comp inner) r

theorem ReducesSub.plug {θ P s t} (ctx : Context) (h : ReducesSub θ P s t) :
    ReducesSub θ P (ctx.plug s) (ctx.plug t) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail (st.plug ctx)

theorem ReducesSub.app {θ P f₁ f₂ u₁ u₂} (hf : ReducesSub θ P f₁ f₂) (hu : ReducesSub θ P u₁ u₂) :
    ReducesSub θ P (.app f₁ u₁) (.app f₂ u₂) :=
  (hf.plug (.appFunction .hole u₁)).trans (hu.plug (.appArgument f₂ .hole))

theorem ReducesSub.mkAppSpine {θ P h₁ h₂ xs ys}
    (hh : ReducesSub θ P h₁ h₂) (hxy : List.Forall₂ (ReducesSub θ P) xs ys) :
    ReducesSub θ P (mkAppSpine h₁ xs) (mkAppSpine h₂ ys) := by
  induction hxy generalizing h₁ h₂ with
  | nil => exact hh
  | cons hx _ ih => exact ih (ReducesSub.app hh hx)

theorem RootStepSub.mono {θ₁ θ₂ : Theory} {P₁ P₂ : RewriteRule → Prop}
    (hext : θ₁.Extends θ₂) (hP : ∀ r, θ₁.rule r → P₁ r → P₂ r)
    {s t : LF.Term} (h : RootStepSub θ₁ P₁ s t) : RootStepSub θ₂ P₂ s t := by
  cases h with
  | beta d b a => exact .beta d b a
  | delta hd => exact .delta (hext.body _ _ hd)
  | rule σ hr hp => exact .rule σ (hext.rule _ hr) (hP _ hr hp)

theorem StepSub.mono {θ₁ θ₂ P₁ P₂} (hext : θ₁.Extends θ₂)
    (hP : ∀ r, θ₁.rule r → P₁ r → P₂ r) {s t} (h : StepSub θ₁ P₁ s t) : StepSub θ₂ P₂ s t := by
  cases h with | inContext c r => exact .inContext c (r.mono hext hP)

theorem ReducesSub.mono {θ₁ θ₂ P₁ P₂} (hext : θ₁.Extends θ₂)
    (hP : ∀ r, θ₁.rule r → P₁ r → P₂ r) {s t} (h : ReducesSub θ₁ P₁ s t) : ReducesSub θ₂ P₂ s t := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail (st.mono hext hP)

theorem RootStepSub.instTerm {θ P} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) (d : Nat)
    {s t : LF.Term} (h : RootStepSub θ P s t) :
    RootStepSub θ P (instantiate σ d s) (instantiate σ d t) := by
  cases h with
  | beta dom body arg =>
      simp only [instantiate, instantiate_subst0]
      exact .beta _ _ _
  | delta hd =>
      simp only [instantiate, instantiate_of_wellScoped (hclosed _ _ hd) σ (Nat.zero_le d)]
      exact .delta hd
  | rule τ hr hp =>
      rw [instantiate_inst_above, instantiate_inst_above]
      exact .rule _ hr hp

theorem StepSub.instTerm {θ P} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) :
    ∀ {s t : LF.Term} (d : Nat), StepSub θ P s t →
      StepSub θ P (instantiate σ d s) (instantiate σ d t) := by
  intro s t d h
  cases h with
  | inContext ctx r =>
      induction ctx generalizing d with
      | hole => exact .inContext .hole (r.instTerm hclosed σ d)
      | appFunction c a ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.appFunction .hole (instantiate σ d a)) (ih d)
      | appArgument f c ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.appArgument (instantiate σ d f) .hole) (ih d)
      | piDomain c b ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.piDomain .hole (instantiate σ (d + 1) b)) (ih d)
      | piBody a c ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.piBody (instantiate σ d a) .hole) (ih (d + 1))
      | lamDomain c b ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.lamDomain .hole (instantiate σ (d + 1) b)) (ih d)
      | lamBody a c ih =>
          simpa [Context.plug, instantiate] using
            StepSub.plug (.lamBody (instantiate σ d a) .hole) (ih (d + 1))

theorem ReducesSub.instantiate_term {θ P} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) (d : Nat)
    {s t : LF.Term} (h : ReducesSub θ P s t) :
    ReducesSub θ P (instantiate σ d s) (instantiate σ d t) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail (st.instTerm hclosed σ d)

theorem StepSub.of_step {θ s t} (h : Step θ s t) : StepSub θ (fun _ => True) s t := by
  cases h with
  | inContext c r =>
      refine .inContext c ?_
      cases r with
      | beta d b a => exact .beta d b a
      | delta hd => exact .delta hd
      | rule σ hr => exact .rule σ hr trivial

theorem Step.instantiate_term {θ} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) (d : Nat)
    {s t : LF.Term} (h : Step θ s t) :
    Step θ (instantiate σ d s) (instantiate σ d t) :=
  ((StepSub.of_step h).instTerm hclosed σ d).toStep

theorem Reduces.instantiate_term {θ} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) (d : Nat)
    {s t : LF.Term} (h : Reduces θ s t) :
    Reduces θ (instantiate σ d s) (instantiate σ d t) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail (Step.instantiate_term hclosed σ d st)

theorem Conv.instantiate_term {θ} (hclosed : θ.ClosedBodies) (σ : Nat → LF.Term) (d : Nat)
    {s t : LF.Term} (h : Conv θ s t) :
    Conv θ (instantiate σ d s) (instantiate σ d t) := by
  induction h with
  | rel _ _ st => exact .rel _ _ (Step.instantiate_term hclosed σ d st)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem Conv.subst0_arg {θ : Theory} (hclosed : θ.ClosedBodies) {u₁ u₂ : LF.Term}
    (hu : Conv θ u₁ u₂) (body : LF.Term) :
    Conv θ (subst0 u₁ body) (subst0 u₂ body) := by
  induction hu with
  | rel _ _ st => exact Conv.subst0_of_step hclosed st body
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem Conv.subst0_both {θ : Theory} (hclosed : θ.ClosedBodies) {u₁ u₂ b₁ b₂ : LF.Term}
    (hu : Conv θ u₁ u₂) (hb : Conv θ b₁ b₂) :
    Conv θ (subst0 u₁ b₁) (subst0 u₂ b₂) :=
  .trans _ _ _ (hb.subst hclosed 0 u₁) (Conv.subst0_arg hclosed hu b₂)

theorem Conv.instantiate_congr {θ : Theory} (hclosed : θ.ClosedBodies)
    {σ τ : Nat → LF.Term} (hagree : ∀ k, Conv θ (σ k) (τ k)) :
    ∀ (t : LF.Term) (d : Nat), Conv θ (instantiate σ d t) (instantiate τ d t)
  | .var i, d => by
      by_cases hi : i < d
      · simp [instantiate, hi]; exact .refl _
      · simpa [instantiate, hi] using (hagree (i - d)).lift hclosed d 0
  | .srt _, _ | .con _, _ => .refl _
  | .app f u, d => Conv.app (Conv.instantiate_congr hclosed hagree f d)
      (Conv.instantiate_congr hclosed hagree u d)
  | .pi a b, d => Conv.pi (Conv.instantiate_congr hclosed hagree a d)
      (Conv.instantiate_congr hclosed hagree b (d + 1))
  | .lam a b, d => Conv.lam (Conv.instantiate_congr hclosed hagree a d)
      (Conv.instantiate_congr hclosed hagree b (d + 1))

theorem Conv.instantiate_congr_on {θ : Theory} (hclosed : θ.ClosedBodies)
    {σ τ : Nat → LF.Term} {allowed : List Nat}
    (hagree : ∀ k ∈ allowed, Conv θ (σ k) (τ k)) :
    ∀ (t : LF.Term) (d : Nat), usesOnly allowed d t = true →
      Conv θ (instantiate σ d t) (instantiate τ d t)
  | .var i, d, hu => by
      by_cases hi : i < d
      · simp [instantiate, hi]; exact .refl _
      · simp only [usesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at hu
        simpa [instantiate, hi] using (hagree _ hu).lift hclosed d 0
  | .srt _, _, _ | .con _, _, _ => .refl _
  | .app f u, d, hu => by
      simp only [usesOnly, Bool.and_eq_true] at hu
      exact Conv.app (Conv.instantiate_congr_on hclosed hagree f d hu.1)
        (Conv.instantiate_congr_on hclosed hagree u d hu.2)
  | .pi a b, d, hu => by
      simp only [usesOnly, Bool.and_eq_true] at hu
      exact Conv.pi (Conv.instantiate_congr_on hclosed hagree a d hu.1)
        (Conv.instantiate_congr_on hclosed hagree b (d + 1) hu.2)
  | .lam a b, d, hu => by
      simp only [usesOnly, Bool.and_eq_true] at hu
      exact Conv.lam (Conv.instantiate_congr_on hclosed hagree a d hu.1)
        (Conv.instantiate_congr_on hclosed hagree b (d + 1) hu.2)

/-- A lambda reduces only to a lambda in a headed theory, componentwise. -/
theorem Reduces.lam_inv {θ : Theory} (hhead : θ.Headed) {dom body target : LF.Term}
    (hred : Reduces θ (.lam dom body) target) :
    ∃ dom' body', target = .lam dom' body' ∧ Reduces θ dom dom' ∧ Reduces θ body body' := by
  induction hred with
  | refl => exact ⟨dom, body, rfl, .refl, .refl⟩
  | tail _ step ih =>
      obtain ⟨d', b', rfl, hd, hb⟩ := ih
      rcases step.lam_inv with root | ⟨next, inner, rfl⟩ | ⟨next, inner, rfl⟩
      · exact (RootStep.not_lam hhead root).elim
      · exact ⟨next, b', rfl, hd.tail inner, hb⟩
      · exact ⟨d', next, rfl, hd, hb.tail inner⟩

theorem Conv.lam_injective {θ : Theory} (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    {d₁ d₂ b₁ b₂ : LF.Term} (h : Conv θ (.lam d₁ b₁) (.lam d₂ b₂)) :
    Conv θ d₁ d₂ ∧ Conv θ b₁ b₂ := by
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp h
  obtain ⟨d₁', b₁', rfl, hd1, hb1⟩ := Reduces.lam_inv hhead h1
  obtain ⟨d₂', b₂', heq, hd2, hb2⟩ := Reduces.lam_inv hhead h2
  cases heq
  exact ⟨.trans _ _ _ hd1.conv (.symm _ _ hd2.conv), .trans _ _ _ hb1.conv (.symm _ _ hb2.conv)⟩

/-- Stage-indexed subject reduction predicate (in well-formed contexts). -/
def SubjectReductionSub (p : Profile) (θ : Theory) (P : RewriteRule → Prop) : Prop :=
  ∀ {Γ : Ctx} {s t T : LF.Term},
    WellFormedCtx p θ Γ → HasType p θ Γ s T → StepSub θ P s t → HasType p θ Γ t T

theorem SubjectReductionSub.reduces {p θ P} (hsr : SubjectReductionSub p θ P)
    {Γ s t T} (hwf : WellFormedCtx p θ Γ) (ht : HasType p θ Γ s T) (hr : ReducesSub θ P s t) :
    HasType p θ Γ t T := by
  induction hr with
  | refl => exact ht
  | tail _ st ih => exact hsr hwf ih st

/-- Stage-indexed `typePreservation`: proves `SubjectReductionSub p θ P` assuming only rules
    satisfying `P` preserve `HasType p θ` (enabling uncircular induction over admission stages!). -/
theorem typePreservation_sub {p : Profile} {θ : Theory} {P : RewriteRule → Prop}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    (hform : θ.FormedSignature p) (hbodies : θ.TypedBodies p)
    (hrules : ∀ r σ Γ T, θ.rule r → P r → WellFormedCtx p θ Γ →
      HasType p θ Γ (inst σ r.lhs) T → HasType p θ Γ (inst σ r.rhs) T) :
    SubjectReductionSub p θ P := by
  intro Γ s t T hwf ht hst
  -- Mirror `TypePreservation.typePreservation` with `RootStepSub` at the root.
  have hroot : ∀ {Γ s t T}, WellFormedCtx p θ Γ → HasType p θ Γ s T → RootStepSub θ P s t →
      HasType p θ Γ t T := by
    intro Γ s t T hwf ht hr
    cases hr with
    | beta dom body arg =>
        obtain ⟨sort, hsf⟩ := HasType.app_correct hcb hct hform hwf ht
        exact HasType.beta_root hcr hhead hcb hct ht hsf
    | delta hd =>
        obtain ⟨decl, hdecl, hconv⟩ := ht.con_inv
        have hbt := hbodies _ _ decl hd hdecl
        have hwk := hbt.weaken_many hcb hct Γ
        rw [List.append_nil, (hcb _ _ hd).lift, (hct _ decl hdecl).lift] at hwk
        rcases ht.con_cases with hsame | ⟨sort, hsf⟩
        · rw [hdecl] at hsame; obtain rfl := Option.some.inj hsame; exact hwk
        · exact .conv hwk hconv hsf
    | rule σ hmem hP => exact hrules _ σ Γ T hmem hP hwf ht
  have step_inv_app : ∀ {f a u}, StepSub θ P (.app f a) u →
      RootStepSub θ P (.app f a) u ∨
        (∃ f', StepSub θ P f f' ∧ u = .app f' a) ∨
        (∃ a', StepSub θ P a a' ∧ u = .app f a') := by
    intro f a u hs
    generalize hsrc : LF.Term.app f a = src at hs
    cases hs with
    | inContext ctx r =>
        cases ctx with
        | hole => simp [Context.plug] at hsrc; subst hsrc; exact Or.inl r
        | appFunction c x =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inl ⟨_, .inContext c r, rfl⟩)
        | appArgument x c =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inr ⟨_, .inContext c r, rfl⟩)
        | _ => simp [Context.plug] at hsrc
  have step_inv_pi : ∀ {a b u}, StepSub θ P (.pi a b) u →
      RootStepSub θ P (.pi a b) u ∨
        (∃ a', StepSub θ P a a' ∧ u = .pi a' b) ∨
        (∃ b', StepSub θ P b b' ∧ u = .pi a b') := by
    intro a b u hs
    generalize hsrc : LF.Term.pi a b = src at hs
    cases hs with
    | inContext ctx r =>
        cases ctx with
        | hole => simp [Context.plug] at hsrc; subst hsrc; exact Or.inl r
        | piDomain c x =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inl ⟨_, .inContext c r, rfl⟩)
        | piBody x c =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inr ⟨_, .inContext c r, rfl⟩)
        | _ => simp [Context.plug] at hsrc
  have step_inv_lam : ∀ {a b u}, StepSub θ P (.lam a b) u →
      RootStepSub θ P (.lam a b) u ∨
        (∃ a', StepSub θ P a a' ∧ u = .lam a' b) ∨
        (∃ b', StepSub θ P b b' ∧ u = .lam a b') := by
    intro a b u hs
    generalize hsrc : LF.Term.lam a b = src at hs
    cases hs with
    | inContext ctx r =>
        cases ctx with
        | hole => simp [Context.plug] at hsrc; subst hsrc; exact Or.inl r
        | lamDomain c x =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inl ⟨_, .inContext c r, rfl⟩)
        | lamBody x c =>
            simp [Context.plug] at hsrc; obtain ⟨rfl, rfl⟩ := hsrc
            exact Or.inr (Or.inr ⟨_, .inContext c r, rfl⟩)
        | _ => simp [Context.plug] at hsrc
  induction ht generalizing t with
  | sort _ => exact (RootStep.not_srt hhead hst.toStep.srt_inv).elim
  | var _ => exact (RootStep.not_var hhead hst.toStep.var_inv).elim
  | con hdecl =>
      generalize hsrc : LF.Term.con _ = src at hst
      cases hst with
      | inContext ctx r =>
          cases ctx with
          | hole => simp [Context.plug] at hsrc; subst hsrc; exact hroot hwf (.con hdecl) r
          | _ => simp [Context.plug] at hsrc
  | pi hdom hbod hpr ihd ihb =>
      rcases step_inv_pi hst with r | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
      · exact (RootStep.not_pi hhead r.toRootStep).elim
      · exact .pi (ihd hwf ha')
          (hbod.convertHead hcb hct (.rel _ _ ha'.toStep) hdom) hpr
      · exact .pi hdom (ihb (.cons hwf hdom) hb') hpr
  | lam hdom hbt hpr hbod ihd _ ihb =>
      rcases step_inv_lam hst with r | ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
      · exact (RootStep.not_lam hhead r.toRootStep).elim
      · have ha't := ihd hwf ha'
        have hbt' := hbt.convertHead hcb hct (.rel _ _ ha'.toStep) hdom
        have hbod' := hbod.convertHead hcb hct (.rel _ _ ha'.toStep) hdom
        exact .conv (.lam ha't hbt' hpr hbod')
          (Conv.pi (.symm _ _ (.rel _ _ ha'.toStep)) (.refl _))
          (.pi hdom hbt hpr)
      · exact .lam hdom hbt hpr (ihb (.cons hwf hdom) hb')
  | app hf ha ihf iha =>
      rcases step_inv_app hst with r | ⟨f', hf', rfl⟩ | ⟨a', ha', rfl⟩
      · exact hroot hwf (.app hf ha) r
      · exact .app (ihf hwf hf') ha
      · have ha't := iha hwf ha'
        obtain ⟨_, hsf⟩ := (HasType.app hf ha).app_correct hcb hct hform hwf
        exact .conv (.app hf ha't)
          (.symm _ _ (Conv.subst0_of_step hcb ha'.toStep _)) hsf
  | conv htm hcv htg ihtm _ =>
      exact .conv (ihtm hwf hst) hcv htg

theorem not_reduces_lam_of_srt {p θ P Γ t s}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hsr : SubjectReductionSub p θ P) (hwf : WellFormedCtx p θ Γ)
    (ht : HasType p θ Γ t (.srt s)) {d b : LF.Term} (hr : ReducesSub θ P t (.lam d b)) :
    False := by
  have hl := hsr.reduces hwf ht hr
  obtain ⟨_, _, _, _, _, _, _, _, hcv⟩ := hl.lam_inv
  exact Conv.srt_ne_pi hcr hhead (.symm _ _ hcv)

/-- Every term typed at a top sort (one with `sortAxiom = none`) in a well-formed context over
    a formed signature is syntactically a sort or a product (zero confluence, zero SR!). -/
theorem HasType.top_sort_shape {p : Profile} {θ : Theory}
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {t : LF.Term} {top : Srt}
    (htop : p.sortAxiom top = none) (ht : HasType p θ Γ t (.srt top)) :
    (∃ s, t = .srt s) ∨ (∃ a b, t = .pi a b) := by
  generalize heq : LF.Term.srt top = T at ht
  induction ht with
  | sort _ => exact Or.inl ⟨_, rfl⟩
  | var hfound =>
      subst heq
      obtain ⟨s, hs⟩ := hwf.lookup_formed hcb hct _ _ hfound
      obtain ⟨t', ht', _⟩ := hs.sort_inv
      rw [htop] at ht'; cases ht'
  | con hdecl =>
      subst heq
      obtain ⟨s, hs⟩ := hform _ _ hdecl
      obtain ⟨t', ht', _⟩ := hs.sort_inv
      rw [htop] at ht'; cases ht'
  | pi _ _ _ _ _ => exact Or.inr ⟨_, _, rfl⟩
  | lam _ _ _ _ _ _ _ => cases heq
  | @app _ f a _ _ hf ha _ _ =>
      have hty := HasType.app hf ha
      rw [← heq] at hty
      obtain ⟨s, hs⟩ := hty.app_correct hcb hct hform hwf
      obtain ⟨t', ht', _⟩ := hs.sort_inv
      rw [htop] at ht'; cases ht'
  | conv _ _ htg _ _ =>
      subst heq
      obtain ⟨t', ht', _⟩ := htg.sort_inv
      rw [htop] at ht'; cases ht'

/-- Under confluence, headedness, and full subject reduction, no term typed at a sort can be
    convertible to a top sort (`Kind`). -/
theorem not_conv_top_sort_of_sr {p : Profile} {θ : Theory}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hsr : SubjectReductionSub p θ (fun _ => True))
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ)
    {A : LF.Term} {s top : Srt} (htop : p.sortAxiom top = none)
    (hA : HasType p θ Γ A (.srt s)) (hcv : Conv θ A (.srt top)) : False := by
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
  have hw : w = .srt top := ((srt_normal hhead top).reflTransGen_eq h2)
  have toSub : ∀ {x y}, Reduces θ x y → ReducesSub θ (fun _ => True) x y := by
    intro x y hr; induction hr with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (StepSub.of_step st)
  have ht := hsr.reduces hwf hA (hw ▸ toSub h1)
  obtain ⟨t', ht', _⟩ := ht.sort_inv
  rw [htop] at ht'; cases ht'

/-- Separation of sorts (`Type` vs `Kind`) under confluence, headedness, and subject reduction. -/
theorem hasType_sort_disjoint {p : Profile} {θ : Theory} (hfun : Functional p)
    (hcr : Confluent (Step θ)) (hhead : θ.Headed) (hcb : θ.ClosedBodies)
    (hsr : SubjectReductionSub p θ (fun _ => True))
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {a b : LF.Term} {s₁ s₂ : Srt}
    (ha : HasType p θ Γ a (.srt s₁)) (hb : HasType p θ Γ b (.srt s₂))
    (hcv : Conv θ a b) : s₁ = s₂ := by
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
  have toSub : ∀ {x y}, Reduces θ x y → ReducesSub θ (fun _ => True) x y := by
    intro x y hr; induction hr with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (StepSub.of_step st)
  have hw1 := hsr.reduces hwf ha (toSub h1)
  have hw2 := hsr.reduces hwf hb (toSub h2)
  exact Conv.srt_injective hcr hhead (HasType.unique hfun hcr hhead hcb w hw1 hw2)

/-- General pattern-variable replacement preserving `HasType` under convertible type-preserving
    assignments (no `SubjectReduction` hypothesis required!). -/
theorem HasType.inst_conv_gen {p : Profile} {θ : Theory}
    (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    {σ τ : Nat → LF.Term} {Γ : Ctx} {allowed : List Nat}
    (hsub : ∀ k ∈ allowed,
      Conv θ (σ k) (τ k) ∧
      ∀ (Δ : Ctx) (U : LF.Term), WellFormedCtx p θ (Δ ++ Γ) →
        HasType p θ (Δ ++ Γ) (lift Δ.length 0 (σ k)) U →
        HasType p θ (Δ ++ Γ) (lift Δ.length 0 (τ k)) U) :
    ∀ {t : LF.Term} {Δ : Ctx} {T : LF.Term},
      usesOnly allowed Δ.length t = true →
      WellFormedCtx p θ (Δ ++ Γ) →
      HasType p θ (Δ ++ Γ) (instantiate σ Δ.length t) T →
      HasType p θ (Δ ++ Γ) (instantiate τ Δ.length t) T := by
  intro t
  induction t with
  | var i =>
      intro Δ T huse hwf ht
      by_cases hi : i < Δ.length
      · simpa [instantiate, hi] using ht
      · simp only [usesOnly, hi, decide_false, Bool.false_or, decide_eq_true_eq] at huse
        simp only [instantiate, hi, ↓reduceIte] at ht ⊢
        exact (hsub _ huse).2 Δ T hwf ht
  | srt s => intro Δ T _ _ ht; exact ht
  | con c => intro Δ T _ _ ht; exact ht
  | pi a b iha ihb =>
      intro Δ T huse hwf ht
      simp only [usesOnly, Bool.and_eq_true] at huse
      simp only [instantiate] at ht ⊢
      obtain ⟨s1, s2, s3, ha, hb, hpr, hcv⟩ := ht.pi_inv
      have ha' := iha huse.1 hwf ha
      have hacv : Conv θ (instantiate σ Δ.length a) (instantiate τ Δ.length a) :=
        Conv.instantiate_congr_on hcb (fun k hk => (hsub k hk).1) a Δ.length huse.1
      have hb_moved : HasType p θ ((instantiate τ Δ.length a :: Δ) ++ Γ)
          (instantiate σ (instantiate τ Δ.length a :: Δ).length b) (.srt s2) := by
        simpa [List.length_cons] using hb.convertHead hcb hct hacv ha
      have hb' := ihb (Δ := instantiate τ Δ.length a :: Δ) huse.2 (.cons hwf ha') hb_moved
      have hpi' : HasType p θ (Δ ++ Γ)
          (.pi (instantiate τ Δ.length a) (instantiate τ (Δ.length + 1) b)) (.srt s3) :=
        .pi ha' (by simpa [List.length_cons] using hb') hpr
      rcases ht.correct hcb hct hform hwf with ⟨top, rfl, _⟩ | ⟨st, hst⟩
      · have hs := Conv.srt_injective hcr hhead hcv
        subst hs; exact hpi'
      · exact .conv hpi' hcv hst
  | lam a b iha ihb =>
      intro Δ T huse hwf ht
      simp only [usesOnly, Bool.and_eq_true] at huse
      simp only [instantiate] at ht ⊢
      obtain ⟨bt, s1, s2, s3, ha, hbt, hpr, hb, hcv⟩ := ht.lam_inv
      have ha' := iha huse.1 hwf ha
      have hacv : Conv θ (instantiate σ Δ.length a) (instantiate τ Δ.length a) :=
        Conv.instantiate_congr_on hcb (fun k hk => (hsub k hk).1) a Δ.length huse.1
      have hbt' := hbt.convertHead hcb hct hacv ha
      have hb_moved : HasType p θ ((instantiate τ Δ.length a :: Δ) ++ Γ)
          (instantiate σ (instantiate τ Δ.length a :: Δ).length b) bt := by
        simpa [List.length_cons] using hb.convertHead hcb hct hacv ha
      have hb' := ihb (Δ := instantiate τ Δ.length a :: Δ) huse.2 (.cons hwf ha') hb_moved
      have hlam' : HasType p θ (Δ ++ Γ)
          (.lam (instantiate τ Δ.length a) (instantiate τ (Δ.length + 1) b))
          (.pi (instantiate τ Δ.length a) bt) :=
        .lam ha' hbt' hpr (by simpa [List.length_cons] using hb')
      have hcv' : Conv θ (.pi (instantiate τ Δ.length a) bt) T :=
        .trans _ _ _ (Conv.pi (.symm _ _ hacv) (.refl _)) hcv
      rcases ht.correct hcb hct hform hwf with ⟨top, rfl, _⟩ | ⟨st, hst⟩
      · exact (Conv.srt_ne_pi hcr hhead (.symm _ _ hcv)).elim
      · exact .conv hlam' hcv' hst
  | app f u ihf ihu =>
      intro Δ T huse hwf ht
      simp only [usesOnly, Bool.and_eq_true] at huse
      simp only [instantiate] at ht ⊢
      obtain ⟨dom, bod, hf, hu, hcv⟩ := ht.app_inv
      have hf' := ihf huse.1 hwf hf
      have hu' := ihu huse.2 hwf hu
      have hucv : Conv θ (instantiate τ Δ.length u) (instantiate σ Δ.length u) :=
        .symm _ _ (Conv.instantiate_congr_on hcb (fun k hk => (hsub k hk).1) u Δ.length huse.2)
      obtain ⟨st, hst⟩ := ht.app_correct hcb hct hform hwf
      exact .conv (.app hf' hu')
        (.trans _ _ _ (Conv.subst0_arg hcb hucv bod) hcv) hst

/-- Discharge the per-variable `HasType.inst_conv_gen` obligation from `HasType Γ (σ k) A` and
    `HasType Γ (τ k) A` whenever `A` is not convertible to any top sort. -/
theorem inst_conv_var_of_sameTy {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    {Γ Δ : Ctx} {s t A U : LF.Term}
    (hwf : WellFormedCtx p θ (Δ ++ Γ))
    (hs : HasType p θ Γ s A) (ht : HasType p θ Γ t A)
    (hnoTop : ∀ top, p.sortAxiom top = none → ¬ Conv θ (lift Δ.length 0 A) (.srt top))
    (hsu : HasType p θ (Δ ++ Γ) (lift Δ.length 0 s) U) :
    HasType p θ (Δ ++ Γ) (lift Δ.length 0 t) U := by
  have hs' := hs.weaken_many hcb hct Δ
  have ht' := ht.weaken_many hcb hct Δ
  have hcv : Conv θ (lift Δ.length 0 A) U := HasType.unique hfun hcr hhead hcb _ hs' hsu
  rcases hsu.correct hcb hct hform hwf with ⟨top, rfl, htop⟩ | ⟨su, hsu'⟩
  · exact (hnoTop top htop hcv).elim
  · exact .conv ht' hcv hsu'

/-- Discharge the per-variable `HasType.inst_conv_gen` obligation using full `SubjectReduction`. -/
theorem inst_conv_var_of_sr {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hsr : SubjectReductionSub p θ (fun _ => True))
    {Γ Δ : Ctx} {s t A U : LF.Term}
    (hwf : WellFormedCtx p θ (Δ ++ Γ))
    (hconv : Conv θ s t) (ht : HasType p θ Γ t A)
    (hsu : HasType p θ (Δ ++ Γ) (lift Δ.length 0 s) U) :
    HasType p θ (Δ ++ Γ) (lift Δ.length 0 t) U := by
  have ht' := ht.weaken_many hcb hct Δ
  have hcvL : Conv θ (lift Δ.length 0 s) (lift Δ.length 0 t) := hconv.lift hcb Δ.length 0
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcvL
  have toSub : ∀ {x y}, Reduces θ x y → ReducesSub θ (fun _ => True) x y := by
    intro x y hr; induction hr with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (StepSub.of_step st)
  have hw1 := hsr.reduces hwf hsu (toSub h1)
  have hw2 := hsr.reduces hwf ht' (toSub h2)
  have hAU : Conv θ (lift Δ.length 0 A) U := HasType.unique hfun hcr hhead hcb w hw2 hw1
  rcases hsu.correct hcb hct hform hwf with ⟨top, rfl, htop⟩ | ⟨su, hsu'⟩
  · rcases ht'.correct hcb hct hform hwf with ⟨topA, htopAeq, _⟩ | ⟨sA, hsA⟩
    · rw [htopAeq] at hAU ht'
      have := Conv.srt_injective hcr hhead hAU
      subst this; exact ht'
    · exact (not_conv_top_sort_of_sr hcr hhead hsr hwf htop hsA hAU).elim
  · exact .conv ht' hAU hsu'

/-- **Exact same-type variable replacement for `HasType.inst_conv_gen`**: holds unconditionally
    when `σ k` and `τ k` share a type `A` whose sort prevents `Conv θ A (.srt .kind)`, or
    when `σ k` and `τ k` have equal top-sort status. -/
theorem inst_conv_of_sr {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) (hform : θ.FormedSignature p)
    (hsr : SubjectReductionSub p θ (fun _ => True))
    {σ τ : Nat → LF.Term} {Γ : Ctx} {allowed : List Nat}
    (hsub : ∀ k ∈ allowed, Conv θ (σ k) (τ k) ∧ ∃ A, HasType p θ Γ (τ k) A)
    {t : LF.Term} {T : LF.Term}
    (huse : usesOnly allowed 0 t = true) (hwf : WellFormedCtx p θ Γ)
    (ht : HasType p θ Γ (inst σ t) T) :
    HasType p θ Γ (inst τ t) T := by
  apply HasType.inst_conv_gen (Δ := []) hcr hhead hcb hct hform (allowed := allowed) _ huse hwf ht
  intro k hk
  obtain ⟨hcv, A, hA⟩ := hsub k hk
  exact ⟨hcv, fun Δ U hwf' hsu =>
    inst_conv_var_of_sr hfun hcr hhead hcb hct hform hsr hwf' hcv hA hsu⟩

/-- Check whether `LF.Term` contains no beta-redex `.app (.lam _ _) _`. -/
def noBetaRedex : LF.Term → Bool
  | .app (.lam _ _) _ => false
  | .app f u => noBetaRedex f && noBetaRedex u
  | .pi a b => noBetaRedex a && noBetaRedex b
  | .lam a b => noBetaRedex a && noBetaRedex b
  | _ => true

def isLamTerm : LF.Term → Bool
  | .lam _ _ => true
  | _ => false

/-! ## Domain-erased lambda-Pi terms, reduction, and conversion (`ETerm`, `ErasedConv`) -/

/-- Lambda-Pi terms with lambda domain annotations erased (matching Dedukti 2.7's `cw/lam-*`
    and `ec/lam` conversion semantics). -/
inductive ETerm where
  | var : Nat → ETerm
  | srt : Srt → ETerm
  | con : String → ETerm
  | pi  : ETerm → ETerm → ETerm
  | lam : ETerm → ETerm
  | app : ETerm → ETerm → ETerm
  deriving DecidableEq, Repr

def elift (d c : Nat) : ETerm → ETerm
  | .var k => .var (if k < c then k else k + d)
  | .srt s => .srt s
  | .con x => .con x
  | .pi a b => .pi (elift d c a) (elift d (c + 1) b)
  | .lam b => .lam (elift d (c + 1) b)
  | .app f u => .app (elift d c f) (elift d c u)

def esubst (j : Nat) (s : ETerm) : ETerm → ETerm
  | .var k => if k = j then s else if j < k then .var (k - 1) else .var k
  | .srt sr => .srt sr
  | .con x => .con x
  | .pi a b => .pi (esubst j s a) (esubst (j + 1) (elift 1 0 s) b)
  | .lam b => .lam (esubst (j + 1) (elift 1 0 s) b)
  | .app f u => .app (esubst j s f) (esubst j s u)

abbrev esubst0 (s b : ETerm) : ETerm := esubst 0 s b

def einstantiate (σ : Nat → ETerm) (d : Nat) : ETerm → ETerm
  | .var i => if i < d then .var i else elift d 0 (σ (i - d))
  | .srt s => .srt s
  | .con c => .con c
  | .pi a b => .pi (einstantiate σ d a) (einstantiate σ (d + 1) b)
  | .lam b => .lam (einstantiate σ (d + 1) b)
  | .app f u => .app (einstantiate σ d f) (einstantiate σ d u)

abbrev einst (σ : Nat → ETerm) (t : ETerm) : ETerm := einstantiate σ 0 t

/-- Erase lambda domain annotations from a Church-style `LF.Term`. -/
def erase : LF.Term → ETerm
  | .var k => .var k
  | .srt s => .srt s
  | .con c => .con c
  | .pi a b => .pi (erase a) (erase b)
  | .lam _ b => .lam (erase b)
  | .app f u => .app (erase f) (erase u)

/-- Right inverse to `erase` inserting dummy `.srt .type` lambda domains. -/
def fillDummy : ETerm → LF.Term
  | .var k => .var k
  | .srt s => .srt s
  | .con c => .con c
  | .pi a b => .pi (fillDummy a) (fillDummy b)
  | .lam b => .lam (.srt .type) (fillDummy b)
  | .app f u => .app (fillDummy f) (fillDummy u)

theorem erase_fillDummy : ∀ e : ETerm, erase (fillDummy e) = e
  | .var _ | .srt _ | .con _ => rfl
  | .pi a b => by simp [fillDummy, erase, erase_fillDummy a, erase_fillDummy b]
  | .lam b => by simp [fillDummy, erase, erase_fillDummy b]
  | .app f u => by simp [fillDummy, erase, erase_fillDummy f, erase_fillDummy u]

theorem erase_lift (d c : Nat) : ∀ t : LF.Term, erase (lift d c t) = elift d c (erase t)
  | .var _ | .srt _ | .con _ => rfl
  | .pi a b => by simp [lift, erase, elift, erase_lift]
  | .lam _ b => by simp [lift, erase, elift, erase_lift]
  | .app f u => by simp [lift, erase, elift, erase_lift]

theorem erase_subst (j : Nat) (s : LF.Term) :
    ∀ t : LF.Term, erase (subst j s t) = esubst j (erase s) (erase t)
  | .var k => by
      simp only [subst, erase, esubst]
      by_cases h1 : k = j
      · simp [h1]
      · by_cases h2 : j < k <;> simp [h1, h2, erase]
  | .srt _ | .con _ => rfl
  | .pi a b => by simp [subst, erase, esubst, erase_subst, erase_lift]
  | .lam _ b => by simp [subst, erase, esubst, erase_subst, erase_lift]
  | .app f u => by simp [subst, erase, esubst, erase_subst]

theorem erase_instantiate (σ : Nat → LF.Term) :
    ∀ (t : LF.Term) (d : Nat),
      erase (instantiate σ d t) = einstantiate (fun k => erase (σ k)) d (erase t)
  | .var i, d => by
      simp only [instantiate, erase, einstantiate]
      by_cases hi : i < d <;> simp [hi, erase, erase_lift]
  | .srt _, _ | .con _, _ => rfl
  | .pi a b, d => by simp [instantiate, erase, einstantiate, erase_instantiate]
  | .lam _ b, d => by simp [instantiate, erase, einstantiate, erase_instantiate]
  | .app f u, d => by simp [instantiate, erase, einstantiate, erase_instantiate]

theorem erase_mkAppSpine (h : LF.Term) (us : List LF.Term) :
    erase (mkAppSpine h us) = us.foldl (fun acc u => .app acc (erase u)) (erase h) := by
  induction us generalizing h with
  | nil => rfl
  | cons u us ih => simpa [erase] using ih (.app h u)

/-- Direct domain-erased translation (total on all terms including `ULam`!). -/
def toETerm? (d : Nat) (gs : List Nat) : TTerm → Option ETerm
  | .bvar j => if j < d then some (.var j) else none
  | .app "Srt" [.app "type" []] => some (.srt .type)
  | .app "Srt" [.app "kind" []] => some (.srt .kind)
  | .app "Const" [m, c] =>
      if closedAtom m && closedAtom c then some (.con (encConst m c)) else none
  | .app "fv" [.app "lv" [.name k]] =>
      (idxOf? k gs).map (fun p => .var (d + p))
  | .app "PVar" [k] =>
      if closedAtom k then some (.var (d + gs.length + encTermNat k)) else none
  | .app "App" [f, u] =>
      match toETerm? d gs f, toETerm? d gs u with
      | some ef, some eu => some (.app ef eu)
      | _, _ => none
  | .app "Pi" [a, .lam b] =>
      match toETerm? d gs a, toETerm? (d + 1) gs b with
      | some ea, some eb => some (.pi ea eb)
      | _, _ => none
  | .app "Lam" [_, .lam b] =>
      (toETerm? (d + 1) gs b).map ETerm.lam
  | .app "ULam" [.lam b] =>
      (toETerm? (d + 1) gs b).map ETerm.lam
  | _ => none

theorem toETerm?_of_elab {d gs t e} (he : Elab d gs t e) : toETerm? d gs t = some (erase e) := by
  induction he with
  | bvar h => simp [toETerm?, erase, h]
  | srtType => rfl
  | srtKind => rfl
  | const hm hc => simp [toETerm?, erase, hm, hc]
  | fv h => simp [toETerm?, freshAtom, erase, h]
  | pvar hk => simp [toETerm?, erase, hk]
  | app _ _ ihf ihu => simp [toETerm?, erase, ihf, ihu]
  | pi _ _ iha ihb => simp [toETerm?, erase, iha, ihb]
  | lam _ _ _ ihb => simp [toETerm?, erase, ihb]
  | ulam _ ihb => simp [toETerm?, erase, ihb]

/-- Any two `Elab` elaborations of the same `TTerm` have identical domain erasure! -/
theorem Elab.erase_eq {d gs t e₁ e₂} (h₁ : Elab d gs t e₁) (h₂ : Elab d gs t e₂) :
    erase e₁ = erase e₂ :=
  Option.some.inj ((toETerm?_of_elab h₁).symm.trans (toETerm?_of_elab h₂))

/-- Domain-erased one-step reduction modulo `θ`. -/
inductive EStep (θ : Theory) : ETerm → ETerm → Prop where
  | beta (body arg : ETerm) : EStep θ (.app (.lam body) arg) (esubst0 arg body)
  | delta {name : String} {body : LF.Term} :
      θ.body name = some body → EStep θ (.con name) (erase body)
  | rule {r : RewriteRule} (σ : Nat → ETerm) :
      θ.rule r → EStep θ (einst σ (erase r.lhs)) (einst σ (erase r.rhs))
  | appL {f f' u : ETerm} : EStep θ f f' → EStep θ (.app f u) (.app f' u)
  | appR {f u u' : ETerm} : EStep θ u u' → EStep θ (.app f u) (.app f u')
  | piL {a a' b : ETerm} : EStep θ a a' → EStep θ (.pi a b) (.pi a' b)
  | piR {a b b' : ETerm} : EStep θ b b' → EStep θ (.pi a b) (.pi a b')
  | lamB {b b' : ETerm} : EStep θ b b' → EStep θ (.lam b) (.lam b')

abbrev EReduces (θ : Theory) : ETerm → ETerm → Prop := Relation.ReflTransGen (EStep θ)
abbrev ErasedConv (θ : Theory) : ETerm → ETerm → Prop := Relation.EqvGen (EStep θ)

theorem EReduces.app {θ f₁ f₂ u₁ u₂} (hf : EReduces θ f₁ f₂) (hu : EReduces θ u₁ u₂) :
    EReduces θ (.app f₁ u₁) (.app f₂ u₂) := by
  have h1 : EReduces θ (.app f₁ u₁) (.app f₂ u₁) := by
    induction hf with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (.appL st)
  have h2 : EReduces θ (.app f₂ u₁) (.app f₂ u₂) := by
    induction hu with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (.appR st)
  exact h1.trans h2

theorem EReduces.conv {θ a b} (h : EReduces θ a b) : ErasedConv θ a b := by
  induction h with
  | refl => exact .refl _
  | tail _ st ih => exact .trans _ _ _ ih (.rel _ _ st)

theorem ErasedConv.app {θ f₁ f₂ u₁ u₂} (hf : ErasedConv θ f₁ f₂) (hu : ErasedConv θ u₁ u₂) :
    ErasedConv θ (.app f₁ u₁) (.app f₂ u₂) := by
  have h1 : ErasedConv θ (.app f₁ u₁) (.app f₂ u₁) := by
    clear hu
    induction hf with
    | rel _ _ st => exact .rel _ _ (.appL st)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have h2 : ErasedConv θ (.app f₂ u₁) (.app f₂ u₂) := by
    clear h1 hf
    induction hu with
    | rel _ _ st => exact .rel _ _ (.appR st)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact .trans _ _ _ h1 h2

theorem ErasedConv.pi {θ a₁ a₂ b₁ b₂} (ha : ErasedConv θ a₁ a₂) (hb : ErasedConv θ b₁ b₂) :
    ErasedConv θ (.pi a₁ b₁) (.pi a₂ b₂) := by
  have h1 : ErasedConv θ (.pi a₁ b₁) (.pi a₂ b₁) := by
    clear hb
    induction ha with
    | rel _ _ st => exact .rel _ _ (.piL st)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  have h2 : ErasedConv θ (.pi a₂ b₁) (.pi a₂ b₂) := by
    clear h1 ha
    induction hb with
    | rel _ _ st => exact .rel _ _ (.piR st)
    | refl _ => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2
  exact .trans _ _ _ h1 h2

theorem ErasedConv.lam {θ b₁ b₂} (hb : ErasedConv θ b₁ b₂) :
    ErasedConv θ (.lam b₁) (.lam b₂) := by
  induction hb with
  | rel _ _ st => exact .rel _ _ (.lamB st)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem EStep.mono {θ₁ θ₂ : Theory} (hext : θ₁.Extends θ₂) {a b : ETerm}
    (h : EStep θ₁ a b) : EStep θ₂ a b := by
  induction h with
  | beta b u => exact .beta b u
  | delta hd => exact .delta (hext.body _ _ hd)
  | rule σ hr => exact .rule σ (hext.rule _ hr)
  | appL _ ih => exact .appL ih
  | appR _ ih => exact .appR ih
  | piL _ ih => exact .piL ih
  | piR _ ih => exact .piR ih
  | lamB _ ih => exact .lamB ih

theorem ErasedConv.mono {θ₁ θ₂ : Theory} (hext : θ₁.Extends θ₂) {a b : ETerm}
    (h : ErasedConv θ₁ a b) : ErasedConv θ₂ a b := by
  induction h with
  | rel _ _ st => exact .rel _ _ (st.mono hext)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem elift_zero : ∀ (t : ETerm) (c : Nat), elift 0 c t = t
  | .var _, _ => by simp [elift]
  | .srt _, _ | .con _, _ => rfl
  | .pi a b, c => by simp [elift, elift_zero a, elift_zero b]
  | .lam b, c => by simp [elift, elift_zero b]
  | .app f u, c => by simp [elift, elift_zero f, elift_zero u]

theorem elift_elift (t : ETerm) (a b c : Nat) :
    elift a c (elift b c t) = elift (a + b) c t := by
  rw [← erase_fillDummy t, ← erase_lift, ← erase_lift, ← erase_lift, lift_lift_same]

theorem EStep.elift_step {θ : Theory} (hcb : θ.ClosedBodies) {a b : ETerm}
    (h : EStep θ a b) (d c : Nat) : EStep θ (elift d c a) (elift d c b) := by
  induction h generalizing c with
  | beta body arg =>
      have h' := congrArg erase (lift_subst0 d c (fillDummy arg) (fillDummy body))
      simp only [subst0, erase_lift, erase_subst, erase_fillDummy] at h'
      change EStep θ (.app (.lam (elift d (c + 1) body)) (elift d c arg))
        (elift d c (esubst 0 arg body))
      rw [h']; exact .beta _ _
  | delta hd =>
      have hcl := congrArg erase ((hcb _ _ hd).lift d c)
      rw [erase_lift] at hcl; simp only [elift, hcl]; exact .delta hd
  | @rule r σ hr =>
      have hl := congrArg erase (lift_instantiate (fun k => fillDummy (σ k)) r.lhs 0 d c)
      have hr' := congrArg erase (lift_instantiate (fun k => fillDummy (σ k)) r.rhs 0 d c)
      simp only [erase_lift, erase_instantiate, erase_fillDummy, Nat.add_zero] at hl hr'
      change EStep θ (elift d c (einstantiate σ 0 (erase r.lhs)))
        (elift d c (einstantiate σ 0 (erase r.rhs)))
      rw [hl, hr']
      exact .rule (fun k => elift d c (σ k)) hr
  | appL _ ih => exact .appL (ih c)
  | appR _ ih => exact .appR (ih c)
  | piL _ ih => exact .piL (ih c)
  | piR _ ih => exact .piR (ih (c + 1))
  | lamB _ ih => exact .lamB (ih (c + 1))

theorem ErasedConv.elift_conv {θ : Theory} (hcb : θ.ClosedBodies) {a b : ETerm}
    (h : ErasedConv θ a b) (d c : Nat) : ErasedConv θ (elift d c a) (elift d c b) := by
  induction h with
  | rel _ _ st => exact .rel _ _ (st.elift_step hcb d c)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

theorem ErasedConv.einstantiate_congr {θ : Theory} (hcb : θ.ClosedBodies)
    {σ τ : Nat → ETerm} (hagree : ∀ k, ErasedConv θ (σ k) (τ k)) :
    ∀ (t : ETerm) (d : Nat), ErasedConv θ (einstantiate σ d t) (einstantiate τ d t)
  | .var i, d => by
      by_cases hi : i < d
      · simp [einstantiate, hi]; exact .refl _
      · simpa [einstantiate, hi] using (hagree (i - d)).elift_conv hcb d 0
  | .srt _, _ | .con _, _ => .refl _
  | .app f u, d => ErasedConv.app (ErasedConv.einstantiate_congr hcb hagree f d)
      (ErasedConv.einstantiate_congr hcb hagree u d)
  | .pi a b, d => ErasedConv.pi (ErasedConv.einstantiate_congr hcb hagree a d)
      (ErasedConv.einstantiate_congr hcb hagree b (d + 1))
  | .lam b, d => ErasedConv.lam (ErasedConv.einstantiate_congr hcb hagree b (d + 1))

theorem step_erases {θ : Theory} {a b : LF.Term} (h : Step θ a b) :
    erase a = erase b ∨ EStep θ (erase a) (erase b) := by
  cases h with
  | inContext ctx r =>
      induction ctx with
      | hole =>
          right
          cases r with
          | beta dom body arg =>
              simp only [Context.plug, erase, subst0, erase_subst]
              exact .beta _ _
          | delta hd => exact .delta hd
          | rule σ hr =>
              simp only [Context.plug, inst, erase_instantiate]
              exact .rule _ hr
      | appFunction _ u ih =>
          rcases ih with heq | hst
          · exact Or.inl (by simp [Context.plug, erase, heq])
          · exact Or.inr (.appL hst)
      | appArgument f _ ih =>
          rcases ih with heq | hst
          · exact Or.inl (by simp [Context.plug, erase, heq])
          · exact Or.inr (.appR hst)
      | piDomain _ b ih =>
          rcases ih with heq | hst
          · exact Or.inl (by simp [Context.plug, erase, heq])
          · exact Or.inr (.piL hst)
      | piBody a _ ih =>
          rcases ih with heq | hst
          · exact Or.inl (by simp [Context.plug, erase, heq])
          · exact Or.inr (.piR hst)
      | lamDomain _ b _ => exact Or.inl rfl
      | lamBody _ _ ih =>
          rcases ih with heq | hst
          · exact Or.inl (by simp [Context.plug, erase, heq])
          · exact Or.inr (.lamB hst)

theorem reduces_erases {θ : Theory} {a b : LF.Term} (h : Reduces θ a b) :
    EReduces θ (erase a) (erase b) := by
  induction h with
  | refl => exact .refl
  | tail _ st ih =>
      rcases step_erases st with heq | hst
      · exact heq ▸ ih
      · exact ih.tail hst

theorem conv_to_erasedConv {θ : Theory} {a b : LF.Term} (h : Conv θ a b) :
    ErasedConv θ (erase a) (erase b) := by
  induction h with
  | rel _ _ st =>
      rcases step_erases st with heq | hst
      · exact heq ▸ .refl _
      · exact .rel _ _ hst
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact .trans _ _ _ ih1 ih2

/-- Matching a left-algebraic left-linear pattern on `erase t` lifts to an exact Church-style
    substitution `σ : Nat → LF.Term` with `t = inst σ p` and `erase (σ k) = eσ k`! -/
theorem lift_algebraic_linear_match :
    ∀ {p t : LF.Term} {hd : Bool} {eσ : Nat → ETerm},
      algebraic hd p = true →
      (patternVars p).Nodup →
      erase t = einst eσ (erase p) →
      ∃ σ : Nat → LF.Term,
        t = inst σ p ∧
        (∀ k, erase (σ k) = eσ k) := by
  intro p
  induction p with
  | var i =>
      intro t hd eσ _ _ heq
      simp only [erase, einst, einstantiate, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero,
        elift_zero] at heq
      refine ⟨Function.update (fun k => fillDummy (eσ k)) i t, ?_, ?_⟩
      · simp [inst_var]
      · intro k
        by_cases hki : k = i
        · subst hki; simp [heq]
        · simp [Function.update_of_ne hki, erase_fillDummy]
  | srt s =>
      intro t hd eσ _ _ heq
      cases t <;> simp [erase, einst, einstantiate] at heq
      subst heq; exact ⟨fun k => fillDummy (eσ k), rfl, fun k => erase_fillDummy _⟩
  | con c =>
      intro t hd eσ _ _ heq
      cases t <;> simp [erase, einst, einstantiate] at heq
      subst heq; exact ⟨fun k => fillDummy (eσ k), rfl, fun k => erase_fillDummy _⟩
  | pi _ _ => intro _ _ _ ha; simp [algebraic] at ha
  | lam _ _ => intro _ _ _ ha; simp [algebraic] at ha
  | app pf pa ihf iha =>
      intro t hd eσ halg hnd heq
      simp only [algebraic, Bool.and_eq_true] at halg
      simp only [patternVars, List.nodup_append] at hnd
      cases t with
      | app tf ta =>
          simp only [erase, einst, einstantiate, ETerm.app.injEq] at heq
          obtain ⟨σf, htf, hef⟩ := ihf halg.1 hnd.1 heq.1
          obtain ⟨σa, hta, hea⟩ := iha halg.2 hnd.2.1 heq.2
          let σ : Nat → LF.Term := fun k => if k ∈ patternVars pf then σf k else σa k
          refine ⟨σ, ?_, ?_⟩
          · rw [inst_app]
            congr 1
            · rw [htf]; apply inst_congr_patternVars halg.1
              intro k hk; simp [σ, hk]
            · rw [hta]; apply inst_congr_patternVars halg.2
              intro k hk
              have hnot : k ∉ patternVars pf := fun hf => hnd.2.2 k hf k hk rfl
              simp [σ, hnot]
          · intro k; by_cases hk : k ∈ patternVars pf <;> simp [σ, hk, hef, hea]
      | _ => simp [erase, einst, einstantiate] at heq

/-- Left-linear, left-algebraic erasure lifting: every `EStep θ (erase t) eu` lifts to a real
    Church-style `Step θ t u` with `erase u = eu`! -/
theorem estep_lift_of_leftLinear {θ : Theory}
    (halg : θ.LeftAlgebraic)
    (hll : ∀ r, θ.rule r → (patternVars r.lhs).Nodup) :
    ∀ {t : LF.Term} {eu : ETerm}, EStep θ (erase t) eu →
      ∃ u : LF.Term, Step θ t u ∧ erase u = eu := by
  intro t eu hst
  generalize he : erase t = et at hst
  induction hst generalizing t with
  | beta body arg =>
      cases t with
      | app f a =>
          cases f with
          | lam dom b =>
              simp only [erase, ETerm.app.injEq, ETerm.lam.injEq] at he
              obtain ⟨rfl, rfl⟩ := he
              exact ⟨subst0 a b, Step.root (.beta dom b a), erase_subst 0 a b⟩
          | _ => simp [erase] at he
      | _ => simp [erase] at he
  | delta hd =>
      cases t with
      | con c =>
          simp only [erase, ETerm.con.injEq] at he; subst he
          exact ⟨_, Step.root (.delta hd), rfl⟩
      | _ => simp [erase] at he
  | @rule r eσ hr =>
      obtain ⟨σ, htlhs, hser⟩ := lift_algebraic_linear_match (halg r hr) (hll r hr) he
      subst htlhs
      refine ⟨inst σ r.rhs, Step.root (.rule σ hr), ?_⟩
      simp only [inst, erase_instantiate]
      have hfn : (fun k => erase (σ k)) = eσ := funext hser
      rw [hfn]
  | appL _ ih =>
      cases t with
      | app f a =>
          simp only [erase, ETerm.app.injEq] at he
          obtain ⟨f', hf', heq⟩ := ih he.1
          exact ⟨.app f' a, hf'.plug (.appFunction .hole a), by simp [erase, heq, he.2]⟩
      | _ => simp [erase] at he
  | appR _ ih =>
      cases t with
      | app f a =>
          simp only [erase, ETerm.app.injEq] at he
          obtain ⟨a', ha', heq⟩ := ih he.2
          exact ⟨.app f a', ha'.plug (.appArgument f .hole), by simp [erase, he.1, heq]⟩
      | _ => simp [erase] at he
  | piL _ ih =>
      cases t with
      | pi a b =>
          simp only [erase, ETerm.pi.injEq] at he
          obtain ⟨a', ha', heq⟩ := ih he.1
          exact ⟨.pi a' b, ha'.plug (.piDomain .hole b), by simp [erase, heq, he.2]⟩
      | _ => simp [erase] at he
  | piR _ ih =>
      cases t with
      | pi a b =>
          simp only [erase, ETerm.pi.injEq] at he
          obtain ⟨b', hb', heq⟩ := ih he.2
          exact ⟨.pi a b', hb'.plug (.piBody a .hole), by simp [erase, he.1, heq]⟩
      | _ => simp [erase] at he
  | lamB _ ih =>
      cases t with
      | lam dom b =>
          simp only [erase, ETerm.lam.injEq] at he
          obtain ⟨b', hb', heq⟩ := ih he
          exact ⟨.lam dom b', hb'.plug (.lamBody dom .hole), by simp [erase, heq]⟩
      | _ => simp [erase] at he

theorem ereduces_lift_of_leftLinear {θ : Theory}
    (halg : θ.LeftAlgebraic)
    (hll : ∀ r, θ.rule r → (patternVars r.lhs).Nodup)
    {t : LF.Term} {eu : ETerm} (hr : EReduces θ (erase t) eu) :
    ∃ u : LF.Term, Reduces θ t u ∧ erase u = eu := by
  generalize he : erase t = et at hr
  induction hr generalizing t with
  | refl => exact ⟨t, .refl, he⟩
  | tail _ st ih =>
      obtain ⟨m, hm, hme⟩ := ih he
      obtain ⟨u, hu, hue⟩ := estep_lift_of_leftLinear halg hll (hme ▸ st)
      exact ⟨u, hm.tail hu, hue⟩

/-- Confluence transfers directly from Church-style `Step θ` to domain-erased `EStep θ` for
    every left-algebraic, left-linear theory! -/
theorem confluent_estep_of_confluent {θ : Theory}
    (hcr : Confluent (Step θ)) (halg : θ.LeftAlgebraic)
    (hll : ∀ r, θ.rule r → (patternVars r.lhs).Nodup) :
    Confluent (EStep θ) := by
  intro e e₁ e₂ h1 h2
  have h0 : erase (fillDummy e) = e := erase_fillDummy e
  obtain ⟨t₁, ht1, he1⟩ := ereduces_lift_of_leftLinear halg hll (h0.symm ▸ h1)
  obtain ⟨t₂, ht2, he2⟩ := ereduces_lift_of_leftLinear halg hll (h0.symm ▸ h2)
  obtain ⟨w, hw1, hw2⟩ := hcr _ _ _ ht1 ht2
  exact ⟨erase w, he1 ▸ reduces_erases hw1, he2 ▸ reduces_erases hw2⟩

/-- Pure one-step β-reduction (independent of delta and rewrite rules). -/
inductive BetaStep : LF.Term → LF.Term → Prop where
  | inContext (ctx : Context) (dom body arg : LF.Term) :
      BetaStep (ctx.plug (.app (.lam dom body) arg)) (ctx.plug (subst0 arg body))

abbrev BetaReduces : LF.Term → LF.Term → Prop := Relation.ReflTransGen BetaStep

/-- Pure β-weak-normalization predicate on well-typed terms of `(p, θ)`. -/
def BetaNormalizing (p : Profile) (θ : Theory) : Prop :=
  ∀ Γ t T, WellFormedCtx p θ Γ → HasType p θ Γ t T →
    ∃ v, BetaReduces t v ∧ noBetaRedex v = true

theorem BetaStep.toStep {θ a b} (h : BetaStep a b) : Step θ a b := by
  cases h with | inContext ctx d b a => exact .inContext ctx (.beta d b a)

theorem BetaReduces.toReduces {θ a b} (h : BetaReduces a b) : Reduces θ a b := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail st.toStep

theorem BetaStep.toStepSub {θ P a b} (h : BetaStep a b) : StepSub θ P a b := by
  cases h with | inContext ctx d b a => exact .inContext ctx (.beta d b a)

theorem BetaReduces.toReducesSub {θ P a b} (h : BetaReduces a b) : ReducesSub θ P a b := by
  induction h with
  | refl => exact .refl
  | tail _ st ih => exact ih.tail st.toStepSub

/-- Two terms with equal erasure simulate each other's pure β-steps (up to erasure). -/
theorem betaStep_sim_erase {a₁ a₂ b₁ : LF.Term}
    (he : erase a₁ = erase a₂) (hst : BetaStep a₁ b₁) :
    ∃ b₂, BetaReduces a₂ b₂ ∧ erase b₁ = erase b₂ := by
  have hstep : erase a₁ = erase b₁ ∨ EStep Theory.empty (erase a₁) (erase b₁) :=
    step_erases hst.toStep
  rcases hstep with heq | hest
  · exact ⟨a₂, .refl, heq.symm.trans he⟩
  · have halg : Theory.empty.LeftAlgebraic := fun _ h => h.elim
    have hll : ∀ r, Theory.empty.rule r → (patternVars r.lhs).Nodup := fun _ h => h.elim
    obtain ⟨b₂, hb2, heb2⟩ := estep_lift_of_leftLinear halg hll (he ▸ hest)
    cases hb2 with
    | inContext ctx r =>
        cases r with
        | beta d b a => exact ⟨_, .single (.inContext ctx d b a), heb2.symm⟩
        | delta hd => cases hd
        | rule _ hr => cases hr

theorem betaReduces_sim_erase {a₁ a₂ b₁ : LF.Term}
    (he : erase a₁ = erase a₂) (hr : BetaReduces a₁ b₁) :
    ∃ b₂, BetaReduces a₂ b₂ ∧ erase b₁ = erase b₂ := by
  induction hr generalizing a₂ with
  | refl => exact ⟨a₂, .refl, he⟩
  | tail _ st ih =>
      obtain ⟨m₂, hm2, hem⟩ := ih he
      obtain ⟨b₂, hb2, heb⟩ := betaStep_sim_erase hem st
      exact ⟨b₂, hm2.trans hb2, heb⟩

/-- Two well-typed β-normal terms with identical domain erasure are Church-style convertible
    (given convertible types when both are lambdas)! -/
theorem conv_of_erase_eq_noBetaRedex {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes) :
    ∀ {e₁ e₂ : LF.Term} {Γ : Ctx} {T₁ T₂ : LF.Term},
      erase e₁ = erase e₂ →
      noBetaRedex e₁ = true →
      HasType p θ Γ e₁ T₁ →
      HasType p θ Γ e₂ T₂ →
      (isLamTerm e₁ = true → Conv θ T₁ T₂) →
      Conv θ e₁ e₂ ∧ Conv θ T₁ T₂ := by
  intro e₁
  induction e₁ with
  | var i =>
      intro e₂ Γ T₁ T₂ he _ h1 h2 _
      cases e₂ <;> simp [erase] at he; subst he
      exact ⟨.refl _, HasType.unique hfun hcr hhead hcb _ h1 h2⟩
  | srt s =>
      intro e₂ Γ T₁ T₂ he _ h1 h2 _
      cases e₂ <;> simp [erase] at he; subst he
      exact ⟨.refl _, HasType.unique hfun hcr hhead hcb _ h1 h2⟩
  | con c =>
      intro e₂ Γ T₁ T₂ he _ h1 h2 _
      cases e₂ <;> simp [erase] at he; subst he
      exact ⟨.refl _, HasType.unique hfun hcr hhead hcb _ h1 h2⟩
  | pi a₁ b₁ iha ihb =>
      intro e₂ Γ T₁ T₂ he hnb h1 h2 _
      cases e₂ with
      | pi a₂ b₂ =>
          simp only [erase, ETerm.pi.injEq] at he
          simp only [noBetaRedex, Bool.and_eq_true] at hnb
          obtain ⟨d1, c1, r1, ha1, hb1, hpr1, hcv1⟩ := h1.pi_inv
          obtain ⟨d2, c2, r2, ha2, hb2, hpr2, hcv2⟩ := h2.pi_inv
          have hnotLamA : isLamTerm a₁ = true → Conv θ (.srt d1) (.srt d2) := by
            intro hl; cases a₁ <;> simp [isLamTerm] at hl
            obtain ⟨_, _, _, _, _, _, _, _, hbad⟩ := ha1.lam_inv
            exact (Conv.srt_ne_pi hcr hhead (.symm _ _ hbad)).elim
          obtain ⟨hca, hcd⟩ := iha he.1 hnb.1 ha1 ha2 hnotLamA
          have hd : d1 = d2 := Conv.srt_injective hcr hhead hcd
          have hb2' := hb2.convertHead hcb hct (.symm _ _ hca) ha2
          have hnotLamB : isLamTerm b₁ = true → Conv θ (.srt c1) (.srt c2) := by
            intro hl; cases b₁ <;> simp [isLamTerm] at hl
            obtain ⟨_, _, _, _, _, _, _, _, hbad⟩ := hb1.lam_inv
            exact (Conv.srt_ne_pi hcr hhead (.symm _ _ hbad)).elim
          obtain ⟨hcb', hcc⟩ := ihb he.2 hnb.2 hb1 hb2' hnotLamB
          have hc : c1 = c2 := Conv.srt_injective hcr hhead hcc
          have hr : r1 = r2 := hfun _ hpr1 _ hpr2 hd hc
          subst hr
          exact ⟨Conv.pi hca hcb', .trans _ _ _ (.symm _ _ hcv1) hcv2⟩
      | _ => simp [erase] at he
  | lam a₁ b₁ _ ihb =>
      intro e₂ Γ T₁ T₂ he hnb h1 h2 hty
      cases e₂ with
      | lam a₂ b₂ =>
          simp only [erase, ETerm.lam.injEq] at he
          simp only [noBetaRedex, Bool.and_eq_true] at hnb
          have hT : Conv θ T₁ T₂ := hty rfl
          obtain ⟨bt1, _, _, _, ha1, _, _, hb1, hcv1⟩ := h1.lam_inv
          obtain ⟨bt2, _, _, _, ha2, _, _, hb2, hcv2⟩ := h2.lam_inv
          have hpi : Conv θ (.pi a₁ bt1) (.pi a₂ bt2) :=
            .trans _ _ _ hcv1 (.trans _ _ _ hT (.symm _ _ hcv2))
          obtain ⟨hca, hcbt⟩ := Conv.pi_injective hcr hhead hpi
          have hb2' := hb2.convertHead hcb hct (.symm _ _ hca) ha2
          obtain ⟨hcb', _⟩ := ihb he hnb.2 hb1 hb2' (fun _ => hcbt)
          exact ⟨Conv.lam hca hcb', hT⟩
      | _ => simp [erase] at he
  | app f₁ u₁ ihf ihu =>
      intro e₂ Γ T₁ T₂ he hnb h1 h2 _
      cases e₂ with
      | app f₂ u₂ =>
          simp only [erase, ETerm.app.injEq] at he
          have hfNotLam : isLamTerm f₁ = false := by
            cases f₁ <;> simp [noBetaRedex, isLamTerm] at hnb ⊢
          have hnb' : noBetaRedex f₁ = true ∧ noBetaRedex u₁ = true := by
            cases f₁ <;> simp [noBetaRedex] at hnb ⊢ <;> exact hnb
          obtain ⟨d1, b1, hf1, hu1, hcv1⟩ := h1.app_inv
          obtain ⟨d2, b2, hf2, hu2, hcv2⟩ := h2.app_inv
          obtain ⟨hcf, hcpi⟩ := ihf he.1 hnb'.1 hf1 hf2 (by simp [hfNotLam])
          obtain ⟨hcd, hcb'⟩ := Conv.pi_injective hcr hhead hcpi
          obtain ⟨hcu, _⟩ := ihu he.2 hnb'.2 hu1 hu2 (fun _ => hcd)
          exact ⟨Conv.app hcf hcu,
            .trans _ _ _ (.symm _ _ hcv1) (.trans _ _ _ (Conv.subst0_both hcb hcu hcb') hcv2)⟩
      | _ => simp [erase] at he

/-- Under β-weak-normalization, left-algebraic left-linear `ErasedConv` between well-typed
    terms lifts back to full Church-style `Conv θ`! -/
theorem erasedConv_implies_conv_of_betaWN {p : Profile} {θ : Theory}
    (hfun : Functional p) (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    (hcb : θ.ClosedBodies) (hct : θ.ClosedTypes)
    (halg : θ.LeftAlgebraic) (hll : ∀ r, θ.rule r → (patternVars r.lhs).Nodup)
    (hsr : SubjectReductionSub p θ (fun _ => True))
    (hbn : BetaNormalizing p θ)
    {Γ : Ctx} (hwf : WellFormedCtx p θ Γ) {a b Ta Tb : LF.Term}
    (ha : HasType p θ Γ a Ta) (hb : HasType p θ Γ b Tb)
    (hty : (∀ s₁ s₂, Ta = .srt s₁ → Tb = .srt s₂ → False) → Conv θ Ta Tb)
    (hec : ErasedConv θ (erase a) (erase b)) :
    Conv θ a b := by
  have hecr := confluent_estep_of_confluent hcr halg hll
  obtain ⟨ew, he1, he2⟩ := hecr.eqvGen_iff_join.mp hec
  obtain ⟨a', ha', hea'⟩ := ereduces_lift_of_leftLinear halg hll he1
  obtain ⟨b', hb', heb'⟩ := ereduces_lift_of_leftLinear halg hll he2
  have toSub : ∀ {x y}, Reduces θ x y → ReducesSub θ (fun _ => True) x y := by
    intro x y hr; induction hr with
    | refl => exact .refl
    | tail _ st ih => exact ih.tail (StepSub.of_step st)
  have ha't := hsr.reduces hwf ha (toSub ha')
  have hb't := hsr.reduces hwf hb (toSub hb')
  obtain ⟨va, hva, hnba⟩ := hbn Γ a' Ta hwf ha't
  obtain ⟨vb, hvb, hev⟩ := betaReduces_sim_erase (hea'.trans heb'.symm) hva
  have hvat := hsr.reduces hwf ha't hva.toReducesSub
  have hvbt := hsr.reduces hwf hb't hvb.toReducesSub
  have hlam : isLamTerm va = true → Conv θ Ta Tb := by
    intro hlv
    apply hty
    intro s₁ _ hTa _
    subst hTa
    cases va <;> simp [isLamTerm] at hlv
    obtain ⟨_, _, _, _, _, _, _, _, hbad⟩ := hvat.lam_inv
    exact Conv.srt_ne_pi hcr hhead (.symm _ _ hbad)
  have hcv := (conv_of_erase_eq_noBetaRedex hfun hcr hhead hcb hct hev hnba hvat hvbt hlam).1
  exact .trans _ _ _ (Reduces.conv (ha'.trans hva.toReduces))
    (.trans _ _ _ hcv (.symm _ _ (Reduces.conv (hb'.trans hvb.toReduces))))

/-! ## Weak-head stuckness (`Stuck`) for `#ASSERTNOT` soundness -/

/-- A term is weak-head stuck if no reduct of it admits a root contraction. -/
def Stuck (θ : Theory) (t : LF.Term) : Prop :=
  ∀ u, Reduces θ t u → ∀ v, ¬ RootStep θ u v

theorem reduces_app_of_stuck {θ : Theory} {f a u : LF.Term}
    (hs : Stuck θ (.app f a)) (hr : Reduces θ (.app f a) u) :
    ∃ f' a', u = .app f' a' ∧ Reduces θ f f' ∧ Reduces θ a a' := by
  induction hr with
  | refl => exact ⟨f, a, rfl, .refl, .refl⟩
  | @tail mid next hmid hst ih =>
      obtain ⟨f', a', rfl, hf, ha⟩ := ih
      rcases hst.app_inv with root | ⟨f'', inner, rfl⟩ | ⟨a'', inner, rfl⟩
      · exact (hs _ hmid _ root).elim
      · exact ⟨f'', a', rfl, hf.tail inner, ha⟩
      · exact ⟨f', a'', rfl, hf, ha.tail inner⟩

theorem stuck_of_srt {θ : Theory} (hhead : θ.Headed) (s : Srt) : Stuck θ (.srt s) := by
  intro u hu v hv
  have := (srt_normal hhead s).reflTransGen_eq hu
  subst this; exact RootStep.not_srt hhead hv

theorem stuck_of_var {θ : Theory} (hhead : θ.Headed) (i : Nat) : Stuck θ (.var i) := by
  intro u hu v hv
  have := (var_normal hhead i).reflTransGen_eq hu
  subst this; exact RootStep.not_var hhead hv

theorem stuck_of_pi {θ : Theory} (hhead : θ.Headed) (a b : LF.Term) : Stuck θ (.pi a b) := by
  intro u hu v hv
  obtain ⟨_, _, rfl, _, _⟩ := hu.pi_inv hhead
  exact RootStep.not_pi hhead hv

theorem stuck_of_lam {θ : Theory} (hhead : θ.Headed) (a b : LF.Term) : Stuck θ (.lam a b) := by
  intro u hu v hv
  obtain ⟨_, _, rfl, _, _⟩ := Reduces.lam_inv hhead hu
  exact RootStep.not_lam hhead hv

theorem stuck_of_rigid_head {θ : Theory} (hhead : θ.Headed) {c : String}
    (hrigid : ¬ θ.Defines c) {t : LF.Term} (hh : headConst t = some c) : Stuck θ t := by
  intro u hu _ hv
  exact RootStep.not_of_rigid hhead hrigid (hu.headConst_rigid hhead hrigid hh) hv

theorem stuck_app_of_atomic_non_lam {θ : Theory} (hhead : θ.Headed) {h : LF.Term}
    (hspec : (∀ u, Reduces θ h u → headConst u = none ∧ isLamTerm u = false) ∧ Stuck θ h)
    (xs : List LF.Term) :
    Stuck θ (mkAppSpine h xs) ∧
      (∀ u, Reduces θ (mkAppSpine h xs) u → headConst u = none ∧ isLamTerm u = false) := by
  induction xs using List.reverseRecOn with
  | nil => exact ⟨hspec.2, hspec.1⟩
  | append_singleton xs x ih =>
      rw [mkAppSpine_app_last]
      have hst : Stuck θ (.app (mkAppSpine h xs) x) := by
        intro u hu v hv
        have hr_step : ∀ {w}, Reduces θ (.app (mkAppSpine h xs) x) w →
            ∃ f' x', w = .app f' x' ∧ Reduces θ (mkAppSpine h xs) f' ∧ Reduces θ x x' := by
          intro w hw
          induction hw with
          | refl => exact ⟨_, _, rfl, .refl, .refl⟩
          | @tail mid next _ hst' ihw =>
              obtain ⟨f', x', rfl, hf', hx'⟩ := ihw
              rcases hst'.app_inv with root | ⟨f'', inf, rfl⟩ | ⟨x'', inx, rfl⟩
              · rcases root.defines hhead with ⟨d, b, _, heq⟩ | ⟨name, hcn, _⟩
                · cases heq; have := (ih.2 _ hf').2; simp [isLamTerm] at this
                · simp [headConst] at hcn; rw [(ih.2 _ hf').1] at hcn; cases hcn
              · exact ⟨f'', x', rfl, hf'.tail inf, hx'⟩
              · exact ⟨f', x'', rfl, hf', hx'.tail inx⟩
        obtain ⟨f', x', rfl, hf', _⟩ := hr_step hu
        rcases hv.defines hhead with ⟨d, b, _, heq⟩ | ⟨name, hcn, _⟩
        · cases heq; have := (ih.2 _ hf').2; simp [isLamTerm] at this
        · simp [headConst] at hcn; rw [(ih.2 _ hf').1] at hcn; cases hcn
      refine ⟨hst, fun u hu => ?_⟩
      obtain ⟨f', x', rfl, hf', _⟩ := reduces_app_of_stuck hst hu
      exact ⟨(ih.2 _ hf').1, rfl⟩

theorem stuck_mkAppSpine_srt {θ : Theory} (hhead : θ.Headed) (s : Srt) (xs : List LF.Term) :
    Stuck θ (mkAppSpine (.srt s) xs) :=
  (stuck_app_of_atomic_non_lam hhead
    ⟨fun u hu => by rw [(srt_normal hhead s).reflTransGen_eq hu]; exact ⟨rfl, rfl⟩,
     stuck_of_srt hhead s⟩ xs).1

theorem stuck_mkAppSpine_var {θ : Theory} (hhead : θ.Headed) (i : Nat) (xs : List LF.Term) :
    Stuck θ (mkAppSpine (.var i) xs) :=
  (stuck_app_of_atomic_non_lam hhead
    ⟨fun u hu => by rw [(var_normal hhead i).reflTransGen_eq hu]; exact ⟨rfl, rfl⟩,
     stuck_of_var hhead i⟩ xs).1

theorem stuck_mkAppSpine_pi {θ : Theory} (hhead : θ.Headed) (a b : LF.Term) (xs : List LF.Term) :
    Stuck θ (mkAppSpine (.pi a b) xs) :=
  (stuck_app_of_atomic_non_lam hhead
    ⟨fun u hu => by obtain ⟨_, _, rfl, _, _⟩ := hu.pi_inv hhead; exact ⟨rfl, rfl⟩,
     stuck_of_pi hhead a b⟩ xs).1

/-- Structural outer tag of an `LF.Term` matching `tm-tag` in `DeduktiKernel.tcalc`. -/
def lfTag : LF.Term → Nat
  | .srt _ => 0
  | .con _ => 1
  | .pi _ _ => 2
  | .lam _ _ => 3
  | .app _ _ => 4
  | .var _ => 5

theorem lfTag_preserved_of_stuck {θ : Theory} (hhead : θ.Headed) {t u : LF.Term}
    (hs : Stuck θ t) (hr : Reduces θ t u) : lfTag u = lfTag t := by
  cases t with
  | srt s => rw [(srt_normal hhead s).reflTransGen_eq hr]
  | var i => rw [(var_normal hhead i).reflTransGen_eq hr]
  | pi a b => obtain ⟨_, _, rfl, _, _⟩ := hr.pi_inv hhead; rfl
  | lam a b => obtain ⟨_, _, rfl, _, _⟩ := Reduces.lam_inv hhead hr; rfl
  | app f a => obtain ⟨_, _, rfl, _, _⟩ := reduces_app_of_stuck hs hr; rfl
  | con c =>
      induction hr with
      | refl => rfl
      | @tail mid next hmid hst ih =>
          cases mid with
          | con _ => exact (hs _ hmid _ hst.con_inv).elim
          | _ => simp [lfTag] at ih

theorem not_conv_of_stuck_tag {θ : Theory} (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    {a b : LF.Term} (ha : Stuck θ a) (hb : Stuck θ b) (hne : lfTag a ≠ lfTag b) :
    ¬ Conv θ a b := by
  intro hcv
  obtain ⟨w, h1, h2⟩ := (conv_iff_joinable hcr).mp hcv
  exact hne ((lfTag_preserved_of_stuck hhead ha h1).symm.trans (lfTag_preserved_of_stuck hhead hb h2))

theorem not_conv_of_stuck_con_ne {θ : Theory} (hcr : Confluent (Step θ))
    {c₁ c₂ : String} (h1 : Stuck θ (.con c₁)) (h2 : Stuck θ (.con c₂)) (hne : c₁ ≠ c₂) :
    ¬ Conv θ (.con c₁) (.con c₂) := by
  have norm : ∀ c, Stuck θ (.con c) → IsNormal (Step θ) (.con c) :=
    fun c hs _ st => hs _ .refl _ st.con_inv
  exact not_conv_of_normal hcr (norm c₁ h1) (norm c₂ h2) (fun h => hne (LF.Term.con.inj h))

theorem not_conv_of_stuck_var_ne {θ : Theory} (hcr : Confluent (Step θ)) (hhead : θ.Headed)
    {i j : Nat} (hne : i ≠ j) : ¬ Conv θ (.var i) (.var j) :=
  not_conv_of_normal hcr (var_normal hhead i) (var_normal hhead j) (fun h => hne (LF.Term.var.inj h))

theorem not_conv_of_stuck_app_left {θ : Theory} (hcr : Confluent (Step θ))
    {f₁ a₁ f₂ a₂ : LF.Term} (h1 : Stuck θ (.app f₁ a₁)) (h2 : Stuck θ (.app f₂ a₂))
    (hne : ¬ Conv θ f₁ f₂) : ¬ Conv θ (.app f₁ a₁) (.app f₂ a₂) := by
  intro hcv
  obtain ⟨w, r1, r2⟩ := (conv_iff_joinable hcr).mp hcv
  obtain ⟨f1', _, rfl, hf1, _⟩ := reduces_app_of_stuck h1 r1
  obtain ⟨f2', _, heq, hf2, _⟩ := reduces_app_of_stuck h2 r2
  cases heq
  exact hne (.trans _ _ _ hf1.conv (.symm _ _ hf2.conv))

theorem not_conv_of_stuck_app_right {θ : Theory} (hcr : Confluent (Step θ))
    {f₁ a₁ f₂ a₂ : LF.Term} (h1 : Stuck θ (.app f₁ a₁)) (h2 : Stuck θ (.app f₂ a₂))
    (hne : ¬ Conv θ a₁ a₂) : ¬ Conv θ (.app f₁ a₁) (.app f₂ a₂) := by
  intro hcv
  obtain ⟨w, r1, r2⟩ := (conv_iff_joinable hcr).mp hcv
  obtain ⟨_, a1', rfl, _, ha1⟩ := reduces_app_of_stuck h1 r1
  obtain ⟨_, a2', heq, _, ha2⟩ := reduces_app_of_stuck h2 r2
  cases heq
  exact hne (.trans _ _ _ ha1.conv (.symm _ _ ha2.conv))

end Mettapedia.GSLT.Compilation.Hosting.EngineStep.DeduktiKernelHelpers

