module

public import Mettapedia.Languages.Megalodon.NativeAdmission
public import Mettapedia.Languages.Megalodon.AdmissionTransport
public import Mettapedia.Languages.Megalodon.BudgetIndependent
public import Mettapedia.Languages.Megalodon.NativeProofEnvironment
public import Mettapedia.Logic.TierZero.LiveGuestViews

public meta import Mettapedia.Languages.Megalodon.NativeAdmission
import all Mettapedia.Languages.Megalodon.NativeAdmission
public meta import Mettapedia.Languages.Megalodon.AdmissionTransport
import all Mettapedia.Languages.Megalodon.AdmissionTransport
public meta import Mettapedia.Languages.Megalodon.BudgetIndependent
import all Mettapedia.Languages.Megalodon.BudgetIndependent
public meta import Mettapedia.Languages.Megalodon.NativeProofEnvironment
import all Mettapedia.Languages.Megalodon.NativeProofEnvironment
public meta import Mettapedia.Logic.TierZero.LiveGuestViews
import all Mettapedia.Logic.TierZero.LiveGuestViews
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# Canonical Egal HOTG primitives, manifest authority, and witnessed conversion

This module packages the store-independent foundations for a live Megalodon / HOTG
resident theorem store plugging into `Mettapedia.Logic.TierZero.LiveGuestViews`:

1. **Canonical Egal HOTG primitive inventory**: the seven Egal primitives
   (`Choice`, `In`, `Empty`, `Union`, `Power`, `Repl`, `UnivOf`) matching the
   profile table of the native checker, together with conservative `primAlias`
   import items and the 64-hex content-hash namespace guard separating stock
   manifest hashes from local interactive names.
2. **Explicit-witness conversion and resource separation**: `checkNorm`,
   `checkDeltaNorm`, and `checkConv` return `LiveGuestViews.Result Tm`, strictly
   separating `.error .incomplete` (fuel exhaustion) from `.error .refused`
   (completed logical refusal). Completed verdicts are monotone in fuel and can
   never flip between acceptance and refusal; every accepted conversion produces
   an independently checked `DefinitionConversionKernel.converts` article.
   Completeness is stated only under explicit normalization witnesses.
3. **Environment extension and closed declared support**: every `NativeAdmission.Admits`
   step (and authenticated manifest replay) extends the environment monotonically
   and preserves `EnvWellDeclared`, enabling earlier proofs and normalized terms
   in a live store to remain valid across fresh `DEFINE` and `PUBLISH` steps via
   `NativeProofEnvironment.inferProof_frame`.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG

open Mettapedia.Languages.Megalodon
open MathdataKernel NativeAdmission NativeSupport EnvironmentDependency NativeProofEnvironment
open FuelledConversionProfile
open Mettapedia.Logic.TierZero.LiveGuestViews

/-! ## 1. Canonical Egal HOTG primitive inventory -/

def setTp : Tp := .base 0
def choiceTp : Tp := .all (.arr (.arr (.var 0) .prop) (.var 0))
def inTp : Tp := .arr setTp (.arr setTp .prop)
def emptyTp : Tp := setTp
def unionTp : Tp := .arr setTp setTp
def powerTp : Tp := .arr setTp setTp
def replTp : Tp := .arr setTp (.arr (.arr setTp setTp) setTp)
def univOfTp : Tp := .arr setTp setTp

/-- The seven primitive types of the Egal HOTG foundation, indexed 0..6:
`0: Choice`, `1: In`, `2: Empty`, `3: Union`, `4: Power`, `5: Repl`, `6: UnivOf`. -/
def egalPrimitives : List Tp :=
  [choiceTp, inTp, emptyTp, unionTp, powerTp, replTp, univOfTp]

/-- Starting environment for the Egal HOTG profile: seven primitive slots, no
parameters, no definitions, and no known propositions. -/
def egalInitialEnv : Environment :=
  { primitives := egalPrimitives }

theorem egalPrimitives_polyWellFormed :
    ∀ tp ∈ egalPrimitives, tp.polyWellFormed 0 = true := by
  intro tp h
  simp only [egalPrimitives, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- A `PRIM` alias from a pinned manifest is a conservative definition pointing
directly to primitive slot `idx`. -/
def primAlias (name : Name) (idx : Nat) (tp : Tp) : Item :=
  .definition name tp (.prim idx)

theorem admits_primAlias {auth : Authority} {fuel : Nat} {env : Environment}
    {name : Name} {idx : Nat} {tp : Tp}
    (fresh : env.lookupTerm? name = none)
    (primAt : env.primitives[idx]? = some tp)
    (wf : tp.polyWellFormed 0 = true) :
    Admits auth fuel env (primAlias name idx tp) (addTerm env ⟨name, tp, some (.prim idx)⟩) :=
  .definition fresh wf rfl (by simp [inferTerm, primAt])

/-- Authenticated HOTG manifest: an explicit profile/grant authority, initial
primitive environment, and ordered import items. -/
structure HOTGManifest where
  authority : Authority
  initial : Environment := egalInitialEnv
  imports : List Item
  deriving DecidableEq, Repr

/-- Hexadecimal digit predicate matching the 64-hex content-hash guard in live
interactive sessions. -/
def isHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

/-- Local interactive `DEFINE` and `PUBLISH` reject 64-hex content hashes so
local spellings can never forge stock content references. -/
def isContentHash (name : Name) : Bool :=
  name.length == 64 && name.toList.all isHexChar

/-! ## 2. Explicit-witness conversion & resource-vs-refusal separation -/

/-- Bounded beta/eta/delta normalization separating resource exhaustion
(`.error .incomplete`) from success. -/
def checkNorm (env : Environment) (fuel : Nat) (t : Tm) : Result Tm :=
  match MathdataKernel.normalize env fuel t with
  | some n => .ok n
  | none => .error .incomplete

/-- Bounded delta-unfolding separating resource exhaustion from success. -/
def checkDeltaNorm (env : Environment) (fuel : Nat) (t : Tm) : Result Tm :=
  match MathdataKernel.deltaNormalize env fuel t with
  | some n => .ok n
  | none => .error .incomplete

/-- Fuel-bounded conversion check returning `.ok normal` on a shared normal form,
`.error .refused` on distinct normal forms, and `.error .incomplete` on resource
exhaustion. -/
def checkConv (env : Environment) (fuel : Nat) (lhs rhs : Tm) : Result Tm :=
  match FuelledConversionProfile.observe env fuel lhs rhs with
  | .exhausted => .error .incomplete
  | .equivalent normal => .ok normal
  | .different _ _ => .error .refused

theorem checkNorm_ok_iff (env : Environment) (fuel : Nat) (t n : Tm) :
    checkNorm env fuel t = .ok n ↔ MathdataKernel.normalize env fuel t = some n := by
  cases h : MathdataKernel.normalize env fuel t <;> simp [checkNorm, h]

theorem checkNorm_incomplete_iff (env : Environment) (fuel : Nat) (t : Tm) :
    checkNorm env fuel t = .error .incomplete ↔ MathdataKernel.normalize env fuel t = none := by
  cases h : MathdataKernel.normalize env fuel t <;> simp [checkNorm, h]

theorem checkNorm_never_refused (env : Environment) (fuel : Nat) (t : Tm) :
    checkNorm env fuel t ≠ .error .refused := by
  cases h : MathdataKernel.normalize env fuel t <;> simp [checkNorm, h]

theorem checkNorm_mono {env : Environment} {t n : Tm} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) (hok : checkNorm env f₁ t = .ok n) :
    checkNorm env f₂ t = .ok n :=
  (checkNorm_ok_iff _ _ _ _).mpr
    (normalize_mono env t n hle ((checkNorm_ok_iff _ _ _ _).mp hok))

theorem checkDeltaNorm_ok_iff (env : Environment) (fuel : Nat) (t n : Tm) :
    checkDeltaNorm env fuel t = .ok n ↔ MathdataKernel.deltaNormalize env fuel t = some n := by
  cases h : MathdataKernel.deltaNormalize env fuel t <;> simp [checkDeltaNorm, h]

theorem checkDeltaNorm_incomplete_iff (env : Environment) (fuel : Nat) (t : Tm) :
    checkDeltaNorm env fuel t = .error .incomplete ↔
      MathdataKernel.deltaNormalize env fuel t = none := by
  cases h : MathdataKernel.deltaNormalize env fuel t <;> simp [checkDeltaNorm, h]

theorem checkDeltaNorm_mono {env : Environment} {t n : Tm} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) (hok : checkDeltaNorm env f₁ t = .ok n) :
    checkDeltaNorm env f₂ t = .ok n :=
  (checkDeltaNorm_ok_iff _ _ _ _).mpr
    (BudgetIndependent.delta_mono env t n hle ((checkDeltaNorm_ok_iff _ _ _ _).mp hok))

theorem checkConv_ok_iff (env : Environment) (fuel : Nat) (lhs rhs n : Tm) :
    checkConv env fuel lhs rhs = .ok n ↔
      MathdataKernel.normalize env fuel lhs = some n ∧
        MathdataKernel.normalize env fuel rhs = some n := by
  rw [← equivalent_iff]
  cases h : FuelledConversionProfile.observe env fuel lhs rhs <;> simp [checkConv, h]

theorem checkConv_refused_iff (env : Environment) (fuel : Nat) (lhs rhs : Tm) :
    checkConv env fuel lhs rhs = .error .refused ↔
      ∃ ln rn, ln ≠ rn ∧ MathdataKernel.normalize env fuel lhs = some ln ∧
        MathdataKernel.normalize env fuel rhs = some rn := by
  cases h : FuelledConversionProfile.observe env fuel lhs rhs with
  | exhausted =>
      simp only [checkConv, h, Except.error.injEq, reduceCtorEq, false_iff]
      rintro ⟨ln, rn, hne, hl, hr⟩
      have hdiff := (different_iff env fuel lhs rhs ln rn).mpr ⟨hne, hl, hr⟩
      rw [h] at hdiff; cases hdiff
  | equivalent n =>
      simp only [checkConv, h, reduceCtorEq, false_iff]
      rintro ⟨ln, rn, hne, hl, hr⟩
      obtain ⟨hl', hr'⟩ := (equivalent_iff env fuel lhs rhs n).mp h
      exact hne ((Option.some.inj (hl.symm.trans hl')).trans (Option.some.inj (hr'.symm.trans hr)))
  | different l r =>
      simp only [checkConv, h, true_iff]
      exact ⟨l, r, (different_iff env fuel lhs rhs l r).mp h⟩

theorem checkConv_incomplete_iff (env : Environment) (fuel : Nat) (lhs rhs : Tm) :
    checkConv env fuel lhs rhs = .error .incomplete ↔
      MathdataKernel.normalize env fuel lhs = none ∨
        MathdataKernel.normalize env fuel rhs = none := by
  cases hl : MathdataKernel.normalize env fuel lhs <;>
  cases hr : MathdataKernel.normalize env fuel rhs <;>
    simp [checkConv, FuelledConversionProfile.observe, hl, hr]
  rename_i a b
  by_cases hsame : a = b <;> simp [hsame]

/-- Every accepted conversion check elaborates into an independently checked
`DefinitionConversionKernel.converts` article. -/
theorem checkConv_article_sound {env : Environment} {fuel : Nat} {lhs rhs normal : Tm}
    (hok : checkConv env fuel lhs rhs = .ok normal) :
    ∃ article, ConversionElaboration.conversionArticle env fuel lhs rhs = some article ∧
      Mettapedia.GSLT.LanguageDef.InferenceChecker.checkRaw
        DefinitionConversionKernel.validated
        (DefinitionConversionKernel.converts
          (ConversionElaboration.encoded env.terms)
          (ConversionElaboration.ETm lhs)
          (ConversionElaboration.ETm rhs)) article = true := by
  have hobs : FuelledConversionProfile.observe env fuel lhs rhs = .equivalent normal :=
    (equivalent_iff env fuel lhs rhs normal).mpr ((checkConv_ok_iff env fuel lhs rhs normal).mp hok)
  exact FuelledConversionProfile.article_sound env fuel lhs rhs normal hobs

/-- Acceptance is monotone in fuel. -/
theorem checkConv_ok_mono {env : Environment} {lhs rhs normal : Tm} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) (hok : checkConv env f₁ lhs rhs = .ok normal) :
    checkConv env f₂ lhs rhs = .ok normal := by
  obtain ⟨hl, hr⟩ := (checkConv_ok_iff env f₁ lhs rhs normal).mp hok
  exact (checkConv_ok_iff env f₂ lhs rhs normal).mpr
    ⟨normalize_mono env lhs normal hle hl, normalize_mono env rhs normal hle hr⟩

/-- Completed logical refusal is monotone in fuel. -/
theorem checkConv_refused_mono {env : Environment} {lhs rhs : Tm} {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) (href : checkConv env f₁ lhs rhs = .error .refused) :
    checkConv env f₂ lhs rhs = .error .refused := by
  obtain ⟨ln, rn, hne, hl, hr⟩ := (checkConv_refused_iff env f₁ lhs rhs).mp href
  exact (checkConv_refused_iff env f₂ lhs rhs).mpr
    ⟨ln, rn, hne, normalize_mono env lhs ln hle hl, normalize_mono env rhs rn hle hr⟩

/-- No pair of terms can be accepted at one fuel bound and logically refused at
another; only `.error .incomplete` can resolve when more fuel is supplied. -/
theorem checkConv_no_flip {env : Environment} {lhs rhs normal : Tm} {f₁ f₂ : Nat}
    (hok : checkConv env f₁ lhs rhs = .ok normal)
    (href : checkConv env f₂ lhs rhs = .error .refused) : False := by
  have h1 := checkConv_ok_mono (Nat.le_max_left f₁ f₂) hok
  have h2 := checkConv_refused_mono (Nat.le_max_right f₁ f₂) href
  rw [h1] at h2
  cases h2

/-- Witnessed conversion completeness: explicit normalization witnesses to a
common normal form guarantee acceptance at the joint fuel bound. -/
theorem checkConv_complete_of_witness {env : Environment} {lhs rhs normal : Tm} {f₁ f₂ : Nat}
    (hl : MathdataKernel.normalize env f₁ lhs = some normal)
    (hr : MathdataKernel.normalize env f₂ rhs = some normal) :
    checkConv env (max f₁ f₂) lhs rhs = .ok normal :=
  (checkConv_ok_iff env (max f₁ f₂) lhs rhs normal).mpr
    ⟨normalize_mono env lhs normal (Nat.le_max_left f₁ f₂) hl,
     normalize_mono env rhs normal (Nat.le_max_right f₁ f₂) hr⟩

/-! ## 3. Declared-support closure and monotonic environment extension -/

/-- The finite set of all currently declared entries in an environment: every
primitive slot, term name, and known proposition name. -/
def envSupport (env : Environment) : Support :=
  ((List.range env.primitives.length).map Dependency.primitive).toFinset ∪
  (env.terms.map (fun d => Dependency.termName d.name)).toFinset ∪
  (env.known.map (fun d => Dependency.knownName d.name)).toFinset

theorem mem_envSupport_primitive {env : Environment} {i : Nat} :
    Dependency.primitive i ∈ envSupport env ↔ i < env.primitives.length := by
  simp [envSupport]

private theorem lookupTermList?_isSome_iff (ds : List TermDecl) (name : Name) :
    (lookupTermList? ds name).isSome ↔ ∃ d ∈ ds, d.name = name := by
  induction ds with
  | nil => simp [lookupTermList?]
  | cons d ds ih =>
      simp only [lookupTermList?]
      by_cases h : d.name = name
      · subst h; simp
      · simp [h, ih]

private theorem lookupKnownList?_isSome_iff (ds : List KnownDecl) (name : Name) :
    (lookupKnownList? ds name).isSome ↔ ∃ d ∈ ds, d.name = name := by
  induction ds with
  | nil => simp [lookupKnownList?]
  | cons d ds ih =>
      simp only [lookupKnownList?]
      by_cases h : d.name = name
      · subst h; simp
      · simp [h, ih]

theorem mem_envSupport_termName {env : Environment} {name : Name} :
    Dependency.termName name ∈ envSupport env ↔ (env.lookupTerm? name).isSome := by
  simp [envSupport, Environment.lookupTerm?, lookupTermList?_isSome_iff]

theorem mem_envSupport_knownName {env : Environment} {name : Name} :
    Dependency.knownName name ∈ envSupport env ↔ (env.lookupKnown? name).isSome := by
  simp [envSupport, Environment.lookupKnown?, lookupKnownList?_isSome_iff]

/-- Every term well-typed in `env` depends only on entries declared in `env`. -/
theorem termSupport_subset_envSupport_of_inferTerm {env : Environment} :
    ∀ {d : Nat} {ctx : List Tp} {t : Tm} {tp : Tp},
      inferTerm env d ctx t = some tp → termSupport t ⊆ envSupport env
  | _, _, .db _, _, _ => Finset.empty_subset _
  | _, _, .named name, _, h => by
      simp only [inferTerm] at h
      have his : (env.lookupTerm? name).isSome := by
        cases hl : env.lookupTerm? name with
        | none => simp [hl] at h
        | some _ => simp
      simpa [termSupport, mem_envSupport_termName] using his
  | _, _, .prim idx, _, h => by
      simp only [inferTerm] at h
      have hlt : idx < env.primitives.length := (List.getElem?_eq_some_iff.mp h).1
      simpa [termSupport, mem_envSupport_primitive] using hlt
  | d, ctx, .app f a, tp, h => by
      cases hf : inferTerm env d ctx f with
      | none => simp [inferTerm, hf] at h
      | some tf =>
          cases tf <;> simp [inferTerm, hf] at h
          case arr dom cod =>
            cases ha : inferTerm env d ctx a with
            | none => simp [ha] at h
            | some ta =>
                exact Finset.union_subset
                  (termSupport_subset_envSupport_of_inferTerm hf)
                  (termSupport_subset_envSupport_of_inferTerm ha)
  | d, ctx, .typeApp f ty, tp, h => by
      cases hwf : ty.plainWellFormed d with
      | false => simp [inferTerm, hwf] at h
      | true =>
          cases hf : inferTerm env d ctx f with
          | none => simp [inferTerm, hwf, hf] at h
          | some tf =>
              simpa only [termSupport] using termSupport_subset_envSupport_of_inferTerm hf
  | d, ctx, .lam ty body, tp, h => by
      cases hwf : ty.plainWellFormed d with
      | false => simp [inferTerm, hwf] at h
      | true =>
          cases hb : inferTerm env d (ty :: ctx) body with
          | none => simp [inferTerm, hwf, hb] at h
          | some tb =>
              simpa only [termSupport] using termSupport_subset_envSupport_of_inferTerm hb
  | d, ctx, .typeLam body, tp, h => by
      cases hb : inferTerm env (d + 1) (ctx.map (Tp.shift 0 1)) body with
      | none => simp [inferTerm, hb] at h
      | some tb =>
              simpa only [termSupport] using termSupport_subset_envSupport_of_inferTerm hb
  | d, ctx, .imp a b, tp, h => by
      cases ha : inferTerm env d ctx a with
      | none => simp [inferTerm, ha] at h
      | some ta =>
          by_cases hpa : ta = .prop
          · subst hpa
            cases hb : inferTerm env d ctx b with
            | none => simp [inferTerm, ha, hb] at h
            | some tb =>
                exact Finset.union_subset
                  (termSupport_subset_envSupport_of_inferTerm ha)
                  (termSupport_subset_envSupport_of_inferTerm hb)
          · simp [inferTerm, ha, hpa] at h
  | d, ctx, .all ty body, tp, h => by
      cases hwf : ty.plainWellFormed d with
      | false => simp [inferTerm, hwf] at h
      | true =>
          cases hb : inferTerm env d (ty :: ctx) body with
          | none => simp [inferTerm, hwf, hb] at h
          | some tb =>
              simpa only [termSupport] using termSupport_subset_envSupport_of_inferTerm hb
  | _, _, .typeAll _, _, h => by simp [inferTerm] at h

/-- Every proposition accepted by `checkProposition` depends only on entries
declared in `env`. -/
theorem termSupport_subset_envSupport_of_checkProposition {env : Environment} :
    ∀ {d : Nat} {ctx : List Tp} {t : Tm},
      checkProposition env d ctx t = true → termSupport t ⊆ envSupport env
  | d, _, .typeAll body, h =>
      by simpa only [termSupport] using
        termSupport_subset_envSupport_of_checkProposition (d := d + 1) (ctx := []) (t := body) h
  | d, ctx, .db _, h => Finset.empty_subset _
  | d, ctx, .named name, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .prim idx, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .app f a, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .lam ty body, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .imp a b, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .all ty body, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .typeApp f ty, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)
  | d, ctx, .typeLam body, h =>
      termSupport_subset_envSupport_of_inferTerm (by simpa [checkProposition] using h)

/-- An environment is well-declared when its declared-entry support is closed
under definition bodies and known propositions. -/
abbrev EnvWellDeclared (env : Environment) : Prop :=
  Closed env (envSupport env)

theorem envWellDeclared_initial (prims : List Tp) :
    EnvWellDeclared { primitives := prims } where
  body _ h := by simp [Environment.lookupTerm?, lookupTermList?] at h
  known _ h := by simp [Environment.lookupKnown?, lookupKnownList?] at h

theorem envWellDeclared_egalInitial : EnvWellDeclared egalInitialEnv :=
  envWellDeclared_initial egalPrimitives

/-- Monotonic environment extension: primitives are unchanged and every earlier
term or known lookup keeps its exact binding. -/
structure EnvExtends (s t : Environment) : Prop where
  primitives : t.primitives = s.primitives
  terms : ∀ name d, s.lookupTerm? name = some d → t.lookupTerm? name = some d
  known : ∀ name p, s.lookupKnown? name = some p → t.lookupKnown? name = some p

theorem EnvExtends.refl (env : Environment) : EnvExtends env env :=
  ⟨rfl, fun _ _ h => h, fun _ _ h => h⟩

theorem EnvExtends.trans {a b c : Environment} (h1 : EnvExtends a b) (h2 : EnvExtends b c) :
    EnvExtends a c :=
  ⟨h2.primitives.trans h1.primitives,
   fun n d h => h2.terms n d (h1.terms n d h),
   fun n p h => h2.known n p (h1.known n p h)⟩

theorem EnvExtends.envSupport_subset {s t : Environment} (hext : EnvExtends s t) :
    envSupport s ⊆ envSupport t := by
  intro dep hmem
  cases dep with
  | primitive i =>
      rw [mem_envSupport_primitive] at hmem ⊢
      rwa [hext.primitives]
  | termName n =>
      rw [mem_envSupport_termName] at hmem ⊢
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hmem
      simp [hext.terms n d hd]
  | knownName n =>
      rw [mem_envSupport_knownName] at hmem ⊢
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp hmem
      simp [hext.known n p hp]

theorem EnvExtends.agreement_envSupport {s t : Environment} (hext : EnvExtends s t) :
    Agreement s t (envSupport s) where
  term {name} hmem := by
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (mem_envSupport_termName.mp hmem)
    rw [hd, hext.terms name d hd]
  primitive {i} _ := by rw [hext.primitives]
  known {name} hmem := by
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp (mem_envSupport_knownName.mp hmem)
    rw [hp, hext.known name p hp]

theorem EnvExtends.of_admits {auth : Authority} {fuel : Nat} {s t : Environment} {item : Item}
    (hadm : Admits auth fuel s item t) : EnvExtends s t :=
  ⟨hadm.primitives, fun _ _ h => hadm.retains_term h, fun _ _ h => hadm.retains_known h⟩

theorem EnvExtends.of_admitsAll {auth : Authority} {fuel : Nat} {s t : Environment}
    {items : List Item} (hadm : AdmitsAll auth fuel s items t) : EnvExtends s t := by
  induction hadm with
  | nil _ => exact .refl _
  | cons first _ ih => exact (EnvExtends.of_admits first).trans ih

theorem EnvWellDeclared.of_addTerm {env : Environment} (hwd : EnvWellDeclared env)
    {decl : TermDecl} (fresh : env.lookupTerm? decl.name = none)
    (hbody : ∀ b, decl.definition = some b → termSupport b ⊆ envSupport env) :
    EnvWellDeclared (addTerm env decl) := by
  have hext : EnvExtends env (addTerm env decl) := by
    refine ⟨rfl, ?_, fun _ _ h => h⟩
    intro n d h
    have hne : decl.name ≠ n := by
      intro eq; subst eq; rw [h] at fresh; cases fresh
    simpa [addTerm, Environment.lookupTerm?, lookupTermList?, hne] using h
  have hsub := hext.envSupport_subset
  refine ⟨?_, ?_⟩
  · intro name d body _ hlook hdef
    simp only [addTerm, Environment.lookupTerm?, lookupTermList?] at hlook
    by_cases hname : decl.name = name
    · subst hname
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      exact (hbody body hdef).trans hsub
    · simp only [beq_iff_eq, hname, ↓reduceIte] at hlook
      have hmem : Dependency.termName name ∈ envSupport env :=
        mem_envSupport_termName.mpr (by simp [Environment.lookupTerm?, hlook])
      exact (hwd.body hmem hlook hdef).trans hsub
  · intro name prop _ hlook
    have hmem : Dependency.knownName name ∈ envSupport env :=
      mem_envSupport_knownName.mpr (by simp [addTerm, Environment.lookupKnown?] at hlook; simp [Environment.lookupKnown?, hlook])
    exact (hwd.known hmem hlook).trans hsub

theorem EnvWellDeclared.of_addKnown {env : Environment} (hwd : EnvWellDeclared env)
    {name : Name} {prop : Tm} (fresh : env.lookupKnown? name = none)
    (hprop : termSupport prop ⊆ envSupport env) :
    EnvWellDeclared (addKnown env name prop) := by
  have hext : EnvExtends env (addKnown env name prop) := by
    refine ⟨rfl, fun _ _ h => h, ?_⟩
    intro n p h
    have hne : name ≠ n := by
      intro eq; subst eq; rw [h] at fresh; cases fresh
    simpa [addKnown, Environment.lookupKnown?, lookupKnownList?, hne] using h
  have hsub := hext.envSupport_subset
  refine ⟨?_, ?_⟩
  · intro tname d body _ hlook hdef
    have hmem : Dependency.termName tname ∈ envSupport env :=
      mem_envSupport_termName.mpr (by simp [addKnown, Environment.lookupTerm?] at hlook; simp [Environment.lookupTerm?, hlook])
    exact (hwd.body hmem hlook hdef).trans hsub
  · intro kname p _ hlook
    simp only [addKnown, Environment.lookupKnown?, lookupKnownList?] at hlook
    by_cases hname : name = kname
    · subst hname
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hlook
      subst hlook
      exact hprop.trans hsub
    · simp only [beq_iff_eq, hname, ↓reduceIte] at hlook
      have hmem : Dependency.knownName kname ∈ envSupport env :=
        mem_envSupport_knownName.mpr (by simp [Environment.lookupKnown?, hlook])
      exact (hwd.known hmem hlook).trans hsub

/-- Every admitted declaration step preserves `EnvWellDeclared`. -/
theorem EnvWellDeclared.of_admits {auth : Authority} {fuel : Nat} {s t : Environment}
    {item : Item} (hwd : EnvWellDeclared s) (hadm : Admits auth fuel s item t) :
    EnvWellDeclared t := by
  cases hadm with
  | parameter fresh _ _ =>
      exact hwd.of_addTerm fresh (fun _ h => by cases h)
  | definition fresh _ _ hty =>
      exact hwd.of_addTerm fresh (fun b hb => by
        cases Option.some.inj hb
        exact termSupport_subset_envSupport_of_inferTerm hty)
  | known fresh hprop _ =>
      exact hwd.of_addKnown fresh (termSupport_subset_envSupport_of_checkProposition hprop)
  | theorem_ fresh hprop _ =>
      exact hwd.of_addKnown fresh (termSupport_subset_envSupport_of_checkProposition hprop)
  | conjecture _ =>
      exact hwd

theorem EnvWellDeclared.of_admitsAll {auth : Authority} {fuel : Nat} {s t : Environment}
    {items : List Item} (hwd : EnvWellDeclared s) (hadm : AdmitsAll auth fuel s items t) :
    EnvWellDeclared t := by
  induction hadm with
  | nil _ => exact hwd
  | cons first _ ih => exact ih (hwd.of_admits first)

/-- Extending a well-declared environment monotonically preserves every earlier
`inferProof` verdict (including exact normalized conclusion) for proofs whose
syntax and hypotheses lie in the earlier declared support. -/
theorem EnvExtends.inferProof_eq {s t : Environment}
    (hwd : EnvWellDeclared s) (hext : EnvExtends s t)
    {fuel : Nat} {ctx : ProofJudgment.Context} {pf : Pf}
    (hctx : ContextSupported (envSupport s) ctx.hypotheses)
    (hpf : proofSupport pf ⊆ envSupport s) :
    inferProof t fuel ctx.typeDepth ctx.terms ctx.hypotheses pf =
      inferProof s fuel ctx.typeDepth ctx.terms ctx.hypotheses pf :=
  inferProof_frame hext.agreement_envSupport hwd hctx hpf

/-- Extending a well-declared environment monotonically preserves `normalize` on
every term whose dependencies were already declared. -/
theorem EnvExtends.normalize_eq {s t : Environment}
    (hwd : EnvWellDeclared s) (hext : EnvExtends s t)
    {fuel : Nat} {tm : Tm} (htm : termSupport tm ⊆ envSupport s) :
    MathdataKernel.normalize t fuel tm = MathdataKernel.normalize s fuel tm :=
  normalize_frame hext.agreement_envSupport hwd htm

/-- Extending a well-declared environment monotonically preserves `checkConv`
(both acceptance, logical refusal, and resource exhaustion) on previously
declared terms. -/
theorem EnvExtends.checkConv_eq {s t : Environment}
    (hwd : EnvWellDeclared s) (hext : EnvExtends s t)
    {fuel : Nat} {lhs rhs : Tm}
    (hl : termSupport lhs ⊆ envSupport s) (hr : termSupport rhs ⊆ envSupport s) :
    checkConv t fuel lhs rhs = checkConv s fuel lhs rhs := by
  simp only [checkConv, FuelledConversionProfile.observe,
    hext.normalize_eq hwd hl, hext.normalize_eq hwd hr]

end Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG

end
