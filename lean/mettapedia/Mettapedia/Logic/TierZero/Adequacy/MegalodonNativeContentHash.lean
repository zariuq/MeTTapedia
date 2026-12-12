module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
public import Mettapedia.Languages.Megalodon.PublicationSHA256

public meta import Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
import all Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls
public meta import Mettapedia.Languages.Megalodon.PublicationSHA256
import all Mettapedia.Languages.Megalodon.PublicationSHA256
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
# Content-hash licensing correspondence for live native Megalodon / HOTG

This module formalizes the exact content-hash licensing layer of `tcalc/mg_content.inc`,
`tcalc/mg_live.inc`, and `tcalc/mg_tcalc.c` on top of `MegalodonNativeStore` and
`Mettapedia.Languages.Megalodon.PublicationSHA256`, strictly separating:

1. **Starting-manifest axiom grants (`ProofRule.grant`)**: admitted exclusively at
   session startup through `loadManifest` under an explicit `NativeAdmission.Authority`,
   marked `isGrant = true`, and tracked chronologically in `Store.support`.
2. **Self-certifying content-hashed `DEFINE` (`defineLicensed`)**: accepted under a
   requested 64-hex digest if and only if the body is well-typed, beta-eta normalizes,
   and `contentId` equals the requested digest. Purely conservative
   (`NativeAdmission.Admits.definition`); adds zero proof occurrences and zero grants.
3. **Self-certifying content-hashed `PUBLISH` (`publishLicensed`)**: accepted under a
   requested 64-hex digest if and only if an existing live closed proof handle proves
   the claim and `contentId` equals the requested digest. Issues a distinct non-grant
   occurrence (`ProofRule.publish`, `isGrant = false`) preserving exact chronological
   grant support (`s'.support id = s.support proofId`). Re-publishing an already-known
   content hash checks `checkConv` against the existing proposition (refusing any
   incompatible collision without assuming hash injectivity) and preserves the original
   binding and all manifest grants.

## Exact native hash encoding scope

- **Proved structurally in the Lean kernel (for every `HashScheme Hash`, including
  `megalodonSHA256Scheme`):** exact domain framing (`be32(1)` index, `be32(7)` pair,
  `be32(8) || be32(tag)` with Mathdata tags `64` and `96..104`), exact LSB-first
  `seo_tp` type bit-serialization (`PublicationSHA256.typeBytes?`), exact 64-hex
  big-endian digest decoding (`decodeDigestPure?` matching `MegalodonNativeHOTG.isContentHash`),
  `liveDigests` symbol lookup (`ml_symbol_digest`), outer `.typeLam` (tag `103`) /
  `.typeAll` (tag `104`) level stripping, expansion of the three distinguished
  polymorphic instances (`ml_special_instance` for `ex`, `eq`, `neq` with HF vs Egal
  branch), beta-eta-only normalization (`Tm.normalize`, matching `tm_nf` without delta
  unfolding of arbitrary definitions), fuel-exhaustion separation (`.incomplete` vs
  `.refused`), collision-independent logical soundness, and starting-manifest grant
  exclusivity (`grant_origin_exclusivity`).
- **Verified executably on `PublicationSHA256.operations` (`MeTTailCore.Crypto.SHA256`):**
  concrete `#guard` stock vectors for `In`, `Empty`, `UnivOf`, `Subq`, `Subq_refl`,
  `empty_in_its_universe`, `liveDigests` propagation, and forged-hash refusals. As in
  `PublicationSHA256`, `MeTTailCore.Crypto.SHA256.sha256Bytes` is an executable SHA-256
  implementation rather than an independently refined FIPS 180-4 specification, and
  logical soundness does not depend on cryptographic collision resistance.
-/

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeContentHash

open Mettapedia.Languages.Megalodon
open MathdataKernel ProofJudgment NativeAdmission NativeSupport EnvironmentDependency
open NativeProofEnvironment FuelledConversionProfile
open PublicationHashRoot PublicationSHA256
open Mettapedia.Logic.TierZero.LiveGuestViews
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeHOTG
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeStore
open Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeControls

/-! ## 1. Pure structural 64-hex digest decoding and `isContentHash` equivalence -/

def hexNib? (c : Char) : Option UInt8 :=
  let v := c.toNat
  if 48 ≤ v ∧ v ≤ 57 then some (UInt8.ofNat (v - 48))
  else if 97 ≤ v ∧ v ≤ 102 then some (UInt8.ofNat (v - 87))
  else if 65 ≤ v ∧ v ≤ 70 then some (UInt8.ofNat (v - 55))
  else none

private theorem hexNib?_isSome_iff (c : Char) :
    (hexNib? c).isSome = true ↔ isHexChar c = true := by
  unfold hexNib? isHexChar
  simp only [Char.le_def, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  change (if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some _
          else if 97 ≤ c.toNat ∧ c.toNat ≤ 102 then some _
          else if 65 ≤ c.toNat ∧ c.toNat ≤ 70 then some _
          else none).isSome = true ↔
    (48 ≤ c.toNat ∧ c.toNat ≤ 57 ∨ 97 ≤ c.toNat ∧ c.toNat ≤ 102) ∨
      65 ≤ c.toNat ∧ c.toNat ≤ 70
  split_ifs <;> simp_all

/-- Purely structural hex-pair decoder (no well-founded recursion), matching
`PublicationSHA256.decodeDigest?` byte-for-byte. -/
def decodeHexPairs? : Option UInt8 → List Char → ByteArray → Option ByteArray
  | none, [], acc => some acc
  | some _, [], _ => none
  | none, c :: rest, acc =>
      match hexNib? c with
      | some hi => decodeHexPairs? (some hi) rest acc
      | none => none
  | some hi, c :: rest, acc =>
      match hexNib? c with
      | some lo => decodeHexPairs? none rest (acc.push ((hi <<< 4) ||| lo))
      | none => none

private theorem decodeHexPairs?_isSome_iff :
    ∀ (cs : List Char) (p : Option UInt8) (acc : ByteArray),
      (decodeHexPairs? p cs acc).isSome = true ↔
        cs.all isHexChar = true ∧ (p.isSome = false ↔ cs.length % 2 = 0) := by
  intro cs
  induction cs with
  | nil =>
      intro p acc
      cases p <;> simp [decodeHexPairs?]
  | cons c rest ih =>
      intro p acc
      cases p with
      | none =>
          simp only [decodeHexPairs?, List.all_cons, Bool.and_eq_true, Option.isSome_none,
            List.length_cons]
          cases hc : hexNib? c with
          | none =>
              have hnot : isHexChar c ≠ true := by
                intro h
                have hs := (hexNib?_isSome_iff c).mpr h
                simp [hc] at hs
              simp [hnot]
          | some hi =>
              have hhex : isHexChar c = true := (hexNib?_isSome_iff c).mp (by simp [hc])
              rw [ih (some hi) acc]
              simp only [hhex, true_and, Option.isSome_some, Bool.true_eq_false, false_iff,
                true_iff]
              constructor
              · rintro ⟨hall, hodd⟩; exact ⟨hall, by omega⟩
              · rintro ⟨hall, heven⟩; exact ⟨hall, by omega⟩
      | some hi =>
          simp only [decodeHexPairs?, List.all_cons, Bool.and_eq_true, Option.isSome_some,
            Bool.true_eq_false, false_iff, List.length_cons]
          cases hc : hexNib? c with
          | none =>
              have hnot : isHexChar c ≠ true := by
                intro h
                have hs := (hexNib?_isSome_iff c).mpr h
                simp [hc] at hs
              simp [hnot]
          | some lo =>
              have hhex : isHexChar c = true := (hexNib?_isSome_iff c).mp (by simp [hc])
              rw [ih none (acc.push ((hi <<< 4) ||| lo))]
              simp only [hhex, true_and, Option.isSome_none, true_iff]
              constructor
              · rintro ⟨hall, heven⟩; exact ⟨hall, by omega⟩
              · rintro ⟨hall, hodd⟩; exact ⟨hall, by omega⟩

/-- Decode one canonical 64-hex-character content identifier into 32 bytes. -/
def decodeDigestPure? (name : Name) : Option Digest :=
  if name.length == 64 then
    decodeHexPairs? none name.toList ByteArray.empty
  else
    none

theorem decodeDigestPure?_isSome_iff_isContentHash (name : Name) :
    (decodeDigestPure? name).isSome = true ↔ isContentHash name = true := by
  unfold decodeDigestPure? isContentHash
  by_cases hlen : name.length = 64
  · have hbeq : (name.length == 64) = true := beq_iff_eq.mpr hlen
    simp only [hbeq, ↓reduceIte, Bool.true_and]
    rw [decodeHexPairs?_isSome_iff]
    have hlistLen : name.toList.length = 64 := by simpa [String.length_toList] using hlen
    simp [hlistLen]
  · have hbeq : (name.length == 64) = false := beq_false_of_ne hlen
    simp [hbeq]

theorem decodeDigestPure?_eq_none_iff (name : Name) :
    decodeDigestPure? name = none ↔ isContentHash name = false := by
  cases h : decodeDigestPure? name with
  | none =>
      have hn : ¬ isContentHash name = true := by
        intro ht
        have hs := (decodeDigestPure?_isSome_iff_isContentHash name).mpr ht
        simp [h] at hs
      cases hb : isContentHash name <;> simp_all
  | some d =>
      have ht : isContentHash name = true :=
        (decodeDigestPure?_isSome_iff_isContentHash name).mp (by simp [h])
      simp [ht]

/-! ## 2. Exact `mg_content.inc` hash scheme, special expansion, and `contentId` -/

/-- Parameterized native content-hash scheme matching `tcalc/mg_content.inc`:
a `PublicationHashRoot.HashOps Hash` instance together with its name decoder
and the three distinguished polymorphic special-instance identifiers (`ex`, `eq`, `neq`). -/
structure HashScheme (Hash : Type) where
  ops : HashOps Hash
  parseName : Name → Option Hash
  named_eq : ops.namedRoot? = parseName
  specialEx : Option Hash
  specialEq : Option Hash
  specialNeq : Option Hash

/-- The stock Megalodon / HOTG SHA-256 hash scheme matching `tcalc/mg_content.inc`,
`tcalc/tc_sha256.h`, and `Mettapedia.Languages.Megalodon.PublicationSHA256`:
- `hashInt32`: `SHA256(be32(1) || be32(n))`
- `hashPair`: `SHA256(be32(7) || left || right)`
- `hashTag`: `SHA256(be32(8) || be32(tag) || root)` (tags `64` and `96..104`)
- `typeRoot?`: `hashTag (SHA256 (seo_tp_bytes tp)) 64`
- `parseName`: 64-hex big-endian `decodeDigestPure?`
- special polymorphic instances: `ex` (`912ad2...`), `eq` (`5a6af3...`), `neq` (`7966a6...`). -/
def megalodonSHA256Scheme : HashScheme Digest where
  ops :=
    { hashInt32 := PublicationSHA256.hashInt32
      hashPair := PublicationSHA256.hashPair
      hashTag := PublicationSHA256.hashTag
      typeRoot? := PublicationSHA256.typeRoot?
      namedRoot? := decodeDigestPure? }
  parseName := decodeDigestPure?
  named_eq := rfl
  specialEx := decodeDigestPure? "912ad2cdc2d23bb8aa0a5070945f2a90976a948b0e8308917244591f3747f099"
  specialEq := decodeDigestPure? "5a6af35fb6d6bea477dd0f822b8e01ca0d57cc50dfd41744307bc94597fdaa4a"
  specialNeq := decodeDigestPure? "7966a66a9bb198103c2a540ccd5ebebdff33c10843cc10eebfc98715e142989c"

def lookupDigest {Hash : Type} : List (Name × Hash) → Name → Option Hash
  | [], _ => none
  | (k, v) :: rest, name => if k == name then some v else lookupDigest rest name

/-- Exact analogue of `tcalc/mg_content.inc:ml_symbol_digest`: checks `liveDigests`
for locally named definitions first, then falls back to `scheme.parseName`. -/
def symbolDigest? {Hash : Type} (scheme : HashScheme Hash)
    (liveDigests : List (Name × Hash)) (name : Name) : Option Hash :=
  match lookupDigest liveDigests name with
  | some d => some d
  | none => scheme.parseName name

/-- `HashOps` equipped with the session's `liveDigests` symbol table. -/
def liveHashOps {Hash : Type} (scheme : HashScheme Hash)
    (liveDigests : List (Name × Hash)) : HashOps Hash :=
  { scheme.ops with namedRoot? := symbolDigest? scheme liveDigests }

/-- Distinguished HF negation reference used by `ml_special_instance` for `neq`
under `Profile.hf`. -/
def hfNegHash : Name :=
  "058f630dd89cad5a22daa56e097e3bdf85ce16ebd3dbf7994e404e2a98800f7f"

/-- Exact analogue of `tcalc/mg_content.inc:ml_special_instance`: expands
distinguished polymorphic `ex`, `eq`, and `neq` type applications prior to
beta-eta normalization. -/
def specialInstance {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) (name : Name) (ty : Tp) :
    Option Tm :=
  match symbolDigest? scheme liveDigests name with
  | none => none
  | some id =>
      if scheme.specialEx = some id then
        let left : Tm := .all ty (.imp (.app (.db 2) (.db 0)) (.db 1))
        some (.lam (.arr ty .prop) (.all .prop (.imp left (.db 0))))
      else if scheme.specialEq = some id then
        let pred : Tp := .arr ty (.arr ty .prop)
        let body : Tm := .all pred (.imp (.app (.app (.db 0) (.db 2)) (.db 1))
                                         (.app (.app (.db 0) (.db 1)) (.db 2)))
        some (.lam ty (.lam ty body))
      else if scheme.specialNeq = some id then
        let pred : Tp := .arr ty (.arr ty .prop)
        let eqBody : Tm := .all pred (.imp (.app (.app (.db 0) (.db 2)) (.db 1))
                                           (.app (.app (.db 0) (.db 1)) (.db 2)))
        let body : Tm :=
          match profile with
          | .hf => .app (.named hfNegHash) eqBody
          | _ => .imp eqBody (.all .prop (.db 0))
        some (.lam ty (.lam ty body))
      else
        none

/-- Exact analogue of `tcalc/mg_content.inc:ml_expand`. -/
def expandSpecial {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) : Tm → Tm
  | .app f x => .app (expandSpecial scheme profile liveDigests f)
                     (expandSpecial scheme profile liveDigests x)
  | .imp p q => .imp (expandSpecial scheme profile liveDigests p)
                     (expandSpecial scheme profile liveDigests q)
  | .all ty b => .all ty (expandSpecial scheme profile liveDigests b)
  | .lam ty b => .lam ty (expandSpecial scheme profile liveDigests b)
  | .typeLam b => .typeLam (expandSpecial scheme profile liveDigests b)
  | .typeAll b => .typeAll (expandSpecial scheme profile liveDigests b)
  | .typeApp (.named name) ty =>
      match specialInstance scheme profile liveDigests name ty with
      | some expanded => expanded
      | none => .typeApp (.named name) ty
  | .typeApp f ty => .typeApp (expandSpecial scheme profile liveDigests f) ty
  | t => t

/-- Strip outer `.typeLam` (for definitions) or `.typeAll` (for theorems),
returning the count of stripped type binders and the inner body. -/
def stripOuterLevels (isDef : Bool) : Tm → Nat × Tm
  | .typeLam body =>
      if isDef then
        let (k, inner) := stripOuterLevels true body
        (k + 1, inner)
      else (0, .typeLam body)
  | .typeAll body =>
      if !isDef then
        let (k, inner) := stripOuterLevels false body
        (k + 1, inner)
      else (0, .typeAll body)
  | t => (0, t)

def rewrapHashTags {Hash : Type} (ops : HashOps Hash) (tag : UInt32) : Nat → Hash → Hash
  | 0, h => h
  | k + 1, h => rewrapHashTags ops tag k (ops.hashTag h tag)

/-! ## 3. Beta-eta normalization (`Tm.normalize`) & fuel-separated `contentId` -/

theorem tmNormalize_mono :
    ∀ {f₁ f₂ : Nat} {t n : Tm}, f₁ ≤ f₂ → Tm.normalize f₁ t = some n → Tm.normalize f₂ t = some n
  | 0, f₂, t, n, _, h => by
      cases f₂ with
      | zero => exact h
      | succ k =>
          simp only [Tm.normalize] at h ⊢
          cases h1 : Tm.normalizeOne t with
          | mk r done =>
              cases done <;> simp [h1] at h ⊢
              exact h
  | f₁ + 1, f₂, t, n, hle, h => by
      cases f₂ with
      | zero => omega
      | succ k =>
          simp only [Tm.normalize] at h ⊢
          cases h1 : Tm.normalizeOne t with
          | mk r done =>
              cases done <;> simp [h1] at h ⊢
              · exact tmNormalize_mono (Nat.le_of_succ_le_succ hle) h
              · exact h

/-- Fuel-bounded beta-eta normalization matching `tcalc/mg_tcalc.c:tm_nf`
(strictly no delta unfolding of named definitions), separating fuel exhaustion
(`.error .incomplete`) from success. -/
def checkTmNorm (fuel : Nat) (t : Tm) : Result Tm :=
  match Tm.normalize fuel t with
  | some n => .ok n
  | none => .error .incomplete

theorem checkTmNorm_ok_iff (fuel : Nat) (t n : Tm) :
    checkTmNorm fuel t = .ok n ↔ Tm.normalize fuel t = some n := by
  cases h : Tm.normalize fuel t <;> simp [checkTmNorm, h]

theorem checkTmNorm_incomplete_iff (fuel : Nat) (t : Tm) :
    checkTmNorm fuel t = .error .incomplete ↔ Tm.normalize fuel t = none := by
  cases h : Tm.normalize fuel t <;> simp [checkTmNorm, h]

theorem checkTmNorm_never_refused (fuel : Nat) (t : Tm) :
    checkTmNorm fuel t ≠ .error .refused := by
  cases h : Tm.normalize fuel t <;> simp [checkTmNorm, h]

theorem checkTmNorm_mono {t n : Tm} {f₁ f₂ : Nat} (hle : f₁ ≤ f₂)
    (hok : checkTmNorm f₁ t = .ok n) : checkTmNorm f₂ t = .ok n :=
  (checkTmNorm_ok_iff _ _ _).mpr (tmNormalize_mono hle ((checkTmNorm_ok_iff _ _ _).mp hok))

/-- Exact Lean model of `tcalc/mg_content.inc:ml_content_id`:
1. strip leading outer `.typeLam` (`isDef = true`, tag `103`) or `.typeAll` (`isDef = false`, tag `104`);
2. expand the 3 distinguished special polymorphic instances (`expandSpecial`);
3. beta-eta normalize (`checkTmNorm fuel`, returning `.error .incomplete` on fuel exhaustion);
4. hash with `PublicationHashRoot.termRoot? (liveHashOps scheme liveDigests)` (returning `.ok none`
   when unrepresentable, e.g. opaque non-hash local parameter or index ≥ 65536);
5. re-wrap `levels` times with `hashTag · (if isDef then 103 else 104)`. -/
def contentId {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) (fuel : Nat)
    (isDef : Bool) (t : Tm) : Result (Option Hash) :=
  let (levels, inner) := stripOuterLevels isDef t
  let expanded := expandSpecial scheme profile liveDigests inner
  match checkTmNorm fuel expanded with
  | .error e => .error e
  | .ok norm =>
      match termRoot? (liveHashOps scheme liveDigests) norm with
      | none => .ok none
      | some root =>
          let tag : UInt32 := if isDef then 103 else 104
          .ok (some (rewrapHashTags scheme.ops tag levels root))

theorem contentId_incomplete_iff {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) (fuel : Nat)
    (isDef : Bool) (t : Tm) :
    contentId scheme profile liveDigests fuel isDef t = .error .incomplete ↔
      Tm.normalize fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) = none := by
  unfold contentId
  dsimp only
  cases h : checkTmNorm fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) with
  | error e =>
      have hne := checkTmNorm_never_refused fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2)
      cases e with
      | incomplete => simpa using (checkTmNorm_incomplete_iff fuel _).mp h
      | refused => exact (hne h).elim
      | disconnected =>
          unfold checkTmNorm at h
          cases hn : Tm.normalize fuel _ <;> simp [hn] at h
  | ok norm =>
      have hs := (checkTmNorm_ok_iff fuel _ _).mp h
      cases htr : termRoot? (liveHashOps scheme liveDigests) norm <;> simp [hs, htr]

theorem contentId_never_refused {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) (fuel : Nat)
    (isDef : Bool) (t : Tm) :
    contentId scheme profile liveDigests fuel isDef t ≠ .error .refused := by
  unfold contentId
  dsimp only
  cases h : checkTmNorm fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) with
  | error e =>
      intro href
      cases Except.error.inj href
      exact checkTmNorm_never_refused _ _ h
  | ok norm =>
      cases htr : termRoot? (liveHashOps scheme liveDigests) norm <;> simp [htr]

theorem contentId_never_disconnected {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) (fuel : Nat)
    (isDef : Bool) (t : Tm) :
    contentId scheme profile liveDigests fuel isDef t ≠ .error .disconnected := by
  unfold contentId
  dsimp only
  cases h : checkTmNorm fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) with
  | error e =>
      unfold checkTmNorm at h
      cases hn : Tm.normalize fuel (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) with
      | some n => simp [hn] at h
      | none =>
          simp only [hn, Except.error.injEq] at h
          cases h
          simp
  | ok norm =>
      cases htr : termRoot? (liveHashOps scheme liveDigests) norm <;> simp [htr]

theorem contentId_ok_mono {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) {f₁ f₂ : Nat}
    (hle : f₁ ≤ f₂) {isDef : Bool} {t : Tm} {res : Option Hash}
    (hok : contentId scheme profile liveDigests f₁ isDef t = .ok res) :
    contentId scheme profile liveDigests f₂ isDef t = .ok res := by
  unfold contentId at hok ⊢
  dsimp only at hok ⊢
  cases h1 : checkTmNorm f₁ (expandSpecial scheme profile liveDigests (stripOuterLevels isDef t).2) with
  | error e => simp [h1] at hok
  | ok norm =>
      simp only [h1] at hok
      rw [checkTmNorm_mono hle h1]
      exact hok

theorem contentId_unique {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (profile : Profile) (liveDigests : List (Name × Hash)) {f₁ f₂ : Nat}
    {isDef : Bool} {t : Tm} {r₁ r₂ : Option Hash}
    (h1 : contentId scheme profile liveDigests f₁ isDef t = .ok r₁)
    (h2 : contentId scheme profile liveDigests f₂ isDef t = .ok r₂) :
    r₁ = r₂ := by
  have h1' := contentId_ok_mono scheme profile liveDigests (Nat.le_max_left f₁ f₂) h1
  have h2' := contentId_ok_mono scheme profile liveDigests (Nat.le_max_right f₁ f₂) h2
  rw [h1'] at h2'
  exact Except.ok.inj h2'

/-! ## 4. Label licensing classification (`ml_label_matches`) -/

/-- Exact analogue of `tcalc/mg_content.inc:ml_label_matches`:
- non-digest local names are unconditionally permitted;
- digest-shaped names are permitted if and only if they match the computed content ID. -/
def labelLicensed {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (name : Name) (actual? : Option Hash) : Bool :=
  match scheme.parseName name with
  | none => true
  | some req => decide (actual? = some req)

/-- Explicit proof-carrying classification of a licensed `DEFINE` or `PUBLISH` name,
distinguishing ordinary local names from self-certifying content hashes. -/
inductive LabelLicense {Hash : Type} (scheme : HashScheme Hash) (name : Name) (actual? : Option Hash) :
    Prop where
  | localName (hlocal : scheme.parseName name = none) :
      LabelLicense scheme name actual?
  | selfCertifying (req : Hash) (hparse : scheme.parseName name = some req)
      (hmatch : actual? = some req) :
      LabelLicense scheme name actual?

theorem labelLicensed_iff {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (name : Name) (actual? : Option Hash) :
    labelLicensed scheme name actual? = true ↔ LabelLicense scheme name actual? := by
  unfold labelLicensed
  cases hp : scheme.parseName name with
  | none =>
      simp only [true_iff]
      exact .localName hp
  | some req =>
      simp only [decide_eq_true_eq]
      constructor
      · intro heq; exact .selfCertifying req hp heq
      · intro hlic
        cases hlic with
        | localName hl => rw [hp] at hl; cases hl
        | selfCertifying r' hp' hm =>
            rw [hp] at hp'
            cases Option.some.inj hp'
            exact hm

/-! ## 5. Content-licensed live store (`ContentStore`, `defineLicensed`, `publishLicensed`) -/

/-- Resident live HOTG store extended with `liveDigests` (`ml_symbol_digest` cache
for locally named definitions whose bodies have valid content hashes). -/
structure ContentStore (Hash : Type) where
  store : Store
  liveDigests : List (Name × Hash) := []
  deriving DecidableEq, Repr

def ContentStore.ofStore {Hash : Type} (s : Store) : ContentStore Hash :=
  { store := s, liveDigests := [] }

def ContentStore.Valid {Hash : Type} (cs : ContentStore Hash) : Prop :=
  cs.store.Valid

/-- Content-licensed `DEFINE` matching `tcalc/mg_live.inc:ml_define`:
- refuses duplicate term names (`env.lookupTerm? name = none`);
- checks typing, beta-eta normalization (`checkTmNorm`), and `Tm.normalizeOne norm = (norm, true)`;
- computes `contentId` (propagating `.error .incomplete` on fuel exhaustion);
- enforces `labelLicensed`: ordinary local names OR self-certifying 64-hex hashes matching `contentId`;
- installs a conservative `Admits.definition`, records `(name, d)` in `liveDigests` when
  `actual? = some d`, and leaves `proofs` and `namedProofs` untouched (zero grants added). -/
def defineLicensed {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (cs : ContentStore Hash) (name : Name) (srcId : Nat) :
    Result (ContentStore Hash × Nat) :=
  let s := cs.store
  if s.env.lookupTerm? name = none then
    match s.terms[srcId]? with
    | none => .error .refused
    | some src =>
        match inferTerm s.env 0 [] src with
        | none => .error .refused
        | some tp =>
            if tp.polyWellFormed 0 = true then
              match checkTmNorm s.fuel src with
              | .error e => .error e
              | .ok norm =>
                  if Tm.normalizeOne norm = (norm, true) ∧ inferTerm s.env 0 [] norm = some tp then
                    match contentId scheme s.authority.profile cs.liveDigests s.fuel true src with
                    | .error e => .error e
                    | .ok actual? =>
                        if labelLicensed scheme name actual? = true then
                          let s1 : Store := { s with env := addTerm s.env ⟨name, tp, some norm⟩ }
                          let (s2, outId) := s1.internTerm (.named name)
                          let digests' :=
                            match actual? with
                            | some d => (name, d) :: cs.liveDigests
                            | none => cs.liveDigests
                          .ok ({ store := s2, liveDigests := digests' }, outId)
                        else .error .refused
                  else .error .refused
            else .error .refused
  else .error .refused

/-- Content-licensed `PUBLISH` matching `tcalc/mg_live.inc:ml_publish_named` and
`tcalc/mg_tcalc.c:install_theorem`:
- requires a closed proof handle `proofId` proving a proposition convertible to `claimId`;
- computes `contentId` (propagating `.error .incomplete` on fuel exhaustion) and checks `labelLicensed`;
- for a **fresh** name (`env.lookupKnown? name = none`), installs `addKnown s.env name claim`,
  appends a distinct `.publish name` handle (`id ≠ proofId`, `isGrant = false`) preserving
  `support`, and registers `(name, id)` in `namedProofs`;
- for an **already-known self-certifying hash** (`parseName name = some req`,
  `env.lookupKnown? name = some oldClaim`), checks `checkConv s.env s.fuel oldClaim claim`
  (refusing incompatible collisions!), preserves `s.env` and `s.namedProofs` unchanged
  (never overwriting an existing binding or manifest grant!), and issues a distinct `.publish name`
  handle preserving `s.support proofId`;
- for an **already-known non-hash local name**, refuses (`.error .refused`). -/
def publishLicensed {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash)
    (cs : ContentStore Hash) (name : Name) (claimId proofId : Nat) :
    Result (ContentStore Hash × Nat) :=
  let s := cs.store
  match s.terms[claimId]?, s.proofs[proofId]? with
  | some claim, some prow =>
      if prow.context = emptyCtx ∧ checkProposition s.env 0 [] claim = true then
        match checkNorm s.env s.fuel claim with
        | .error e => .error e
        | .ok normClaim =>
            if normClaim = prow.proposition then
              match contentId scheme s.authority.profile cs.liveDigests s.fuel false claim with
              | .error e => .error e
              | .ok actual? =>
                  if labelLicensed scheme name actual? = true then
                    match s.env.lookupKnown? name with
                    | none =>
                        let id := s.proofs.size
                        let row : ProofRow :=
                          ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩
                        let next : Store :=
                          { s with
                            env := addKnown s.env name claim
                            proofs := s.proofs.push row
                            namedProofs := (name, id) :: s.namedProofs }
                        .ok ({ cs with store := next }, id)
                    | some oldClaim =>
                        match scheme.parseName name with
                        | none => .error .refused
                        | some _ =>
                            match checkConv s.env s.fuel oldClaim claim with
                            | .error e => .error e
                            | .ok _ =>
                                let id := s.proofs.size
                                let row : ProofRow :=
                                  ⟨.publish name, emptyCtx, normClaim, oldClaim, [proofId]⟩
                                let next : Store :=
                                  { s with proofs := s.proofs.push row }
                                .ok ({ cs with store := next }, id)
                  else .error .refused
            else .error .refused
      else .error .refused
  | _, _ => .error .refused

/-! ## 6. Helper invariance lemmas and core soundness / correspondence theorems -/

private theorem valid_extend_env_store {s : Store} (hv : s.Valid) {env' : Environment}
    (hwd' : EnvWellDeclared env') (hext : EnvExtends s.env env') :
    ({ s with env := env' } : Store).Valid where
  wellDeclared := hwd'
  contextsSupported i ctx hc :=
    fun p hp => (hv.contextsSupported i ctx hc p hp).trans hext.envSupport_subset
  parentsLt := hv.parentsLt
  namedValid name h hn := by
    obtain ⟨row, hr, hpn, hlk⟩ := hv.namedValid name h hn
    exact ⟨row, hr, hpn, hext.known name row.displayProp hlk⟩
  rowsSound i row hr := (hv.rowsSound i row hr).transport hv.wellDeclared hext

private theorem valid_push_proof {s : Store} (hv : s.Valid) (row : ProofRow)
    (hpar : ∀ p ∈ row.parents, p < s.proofs.size) (hsound : RowSound s.env row) :
    ({ s with proofs := s.proofs.push row } : Store).Valid where
  wellDeclared := hv.wellDeclared
  contextsSupported := hv.contextsSupported
  parentsLt i r hr := by
    by_cases hlt : i < s.proofs.size
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
      exact hv.parentsLt i r hr
    · by_cases heq : i = s.proofs.size
      · subst heq
        rw [Array.getElem?_push_size] at hr
        cases Option.some.inj hr
        exact hpar
      · have hnone : (s.proofs.push row)[i]? = none :=
          Array.getElem?_eq_none (by simp; omega)
        rw [hnone] at hr
        cases hr
  namedValid name h hn := by
    obtain ⟨r, hr, hpn, hlk⟩ := hv.namedValid name h hn
    have hlt : h < s.proofs.size := (Array.getElem?_eq_some_iff.mp hr).1
    refine ⟨r, ?_, hpn, hlk⟩
    rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt]
    exact hr
  rowsSound i r hr := by
    by_cases hlt : i < s.proofs.size
    · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
      exact hv.rowsSound i r hr
    · by_cases heq : i = s.proofs.size
      · subst heq
        rw [Array.getElem?_push_size] at hr
        cases Option.some.inj hr
        exact hsound
      · have hnone : (s.proofs.push row)[i]? = none :=
          Array.getElem?_eq_none (by simp; omega)
        rw [hnone] at hr
        cases hr

/-- Soundness and exact license classification for `defineLicensed`:
preserves `Store.Valid`, extends `env` conservatively (`Admits.definition`),
leaves `proofs` and `namedProofs` completely unchanged (zero grants added),
and produces an explicit `LabelLicense` (either `.localName` or `.selfCertifying req`). -/
theorem defineLicensed_valid {Hash : Type} [DecidableEq Hash] {scheme : HashScheme Hash}
    {cs cs' : ContentStore Hash} {name : Name} {srcId outId : Nat}
    (hv : cs.Valid) (hok : defineLicensed scheme cs name srcId = .ok (cs', outId)) :
    cs'.Valid ∧ EnvExtends cs.store.env cs'.store.env ∧
    cs'.store.proofs = cs.store.proofs ∧ cs'.store.namedProofs = cs.store.namedProofs ∧
    ∃ src tp norm actual?,
      cs.store.terms[srcId]? = some src ∧
      contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel true src = .ok actual? ∧
      LabelLicense scheme name actual? ∧
      Admits cs.store.authority cs.store.fuel cs.store.env (.definition name tp norm) cs'.store.env := by
  unfold defineLicensed at hok
  dsimp only at hok
  by_cases hfresh : cs.store.env.lookupTerm? name = none
  · simp only [hfresh, ↓reduceIte] at hok
    cases hs : cs.store.terms[srcId]? <;> simp only [hs] at hok <;> try cases hok
    rename_i src
    cases hty : inferTerm cs.store.env 0 [] src <;> simp only [hty] at hok <;> try cases hok
    rename_i tp
    by_cases hwf : tp.polyWellFormed 0 = true
    · simp only [hwf, ↓reduceIte] at hok
      cases hn : checkTmNorm cs.store.fuel src <;> simp only [hn] at hok <;> try cases hok
      rename_i norm
      by_cases hchk : Tm.normalizeOne norm = (norm, true) ∧ inferTerm cs.store.env 0 [] norm = some tp
      · simp only [hchk, and_self, ↓reduceIte] at hok
        cases hcid : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel true src <;>
          simp only [hcid] at hok <;> try cases hok
        rename_i actual?
        by_cases hlic : labelLicensed scheme name actual? = true
        · simp only [hlic, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          have hadm : Admits cs.store.authority cs.store.fuel cs.store.env (.definition name tp norm)
              (addTerm cs.store.env ⟨name, tp, some norm⟩) :=
            .definition hfresh hwf hchk.1 hchk.2
          have hext := EnvExtends.of_admits hadm
          have hv1 := valid_extend_env_store hv (hv.wellDeclared.of_admits hadm) hext
          have hv2 : (({ cs.store with env := addTerm cs.store.env ⟨name, tp, some norm⟩ } : Store).internTerm
              (.named name)).1.Valid := hv1.internTerm (.named name)
          refine ⟨hv2, ?_, rfl, rfl, src, tp, norm, actual?, rfl, hcid,
            (labelLicensed_iff scheme name actual?).mp hlic, ?_⟩
          · exact hext
          · exact hadm
        · simp only [hlic, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
      · simp only [hchk, ↓reduceIte] at hok; cases hok
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
  · simp only [hfresh, ↓reduceIte] at hok; cases hok

/-- `defineLicensed` refuses any digest-shaped name whose computed `contentId`
does not match (forged hash or unrepresentable body). -/
theorem defineLicensed_refuses_mismatched_hash {Hash : Type} [DecidableEq Hash]
    {scheme : HashScheme Hash} {cs : ContentStore Hash} {name : Name} {srcId : Nat}
    {src : Tm} {req : Hash} {actual? : Option Hash}
    (hs : cs.store.terms[srcId]? = some src)
    (hparse : scheme.parseName name = some req)
    (hcid : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel true src =
      .ok actual?)
    (hne : actual? ≠ some req) :
    defineLicensed scheme cs name srcId = .error .refused ∨
      defineLicensed scheme cs name srcId = .error .incomplete := by
  unfold defineLicensed
  dsimp only
  by_cases hfresh : cs.store.env.lookupTerm? name = none
  · simp only [hfresh, ↓reduceIte, hs]
    cases hty : inferTerm cs.store.env 0 [] src with
    | none => exact Or.inl rfl
    | some tp =>
        by_cases hwf : tp.polyWellFormed 0 = true
        · simp only [hwf, ↓reduceIte]
          cases hn : checkTmNorm cs.store.fuel src with
          | error e =>
              cases e with
              | refused => exact Or.inl rfl
              | incomplete => exact Or.inr rfl
              | disconnected =>
                  unfold checkTmNorm at hn
                  cases htm : Tm.normalize cs.store.fuel src <;> simp [htm] at hn
          | ok norm =>
              by_cases hchk : Tm.normalizeOne norm = (norm, true) ∧
                  inferTerm cs.store.env 0 [] norm = some tp
              · simp only [hchk, and_self, ↓reduceIte, hcid]
                have hlic : labelLicensed scheme name actual? = false := by
                  simp [labelLicensed, hparse, hne]
                simp [hlic]
              · simp only [hchk, ↓reduceIte]; simp
        · simp only [hwf, Bool.false_eq_true, ↓reduceIte]; simp
  · simp only [hfresh, ↓reduceIte]; simp

/-- Soundness, exact license classification, grant preservation, and collision-safety
for `publishLicensed`:
- preserves `Store.Valid` and `EnvExtends`;
- issues a distinct non-grant handle `id = cs.store.proofs.size ≠ proofId` with
  `ProofRule.publish name` (`isGrant = false`) and exact support `s'.support id = s.support proofId`;
- produces an explicit `LabelLicense` (`.localName` or `.selfCertifying req`) and a
  checked `MathdataKernel.checkProof = true` derivation;
- when `name` is fresh, produces `NativeAdmission.Admits.theorem_`; when `name` is an
  already-known self-certifying hash, preserves `s.env` and `s.namedProofs` unchanged
  (never overwriting an existing binding or manifest grant!). -/
theorem publishLicensed_valid {Hash : Type} [DecidableEq Hash] {scheme : HashScheme Hash}
    {cs cs' : ContentStore Hash} {name : Name} {claimId proofId id : Nat}
    (hv : cs.Valid) (hok : publishLicensed scheme cs name claimId proofId = .ok (cs', id)) :
    cs'.Valid ∧ EnvExtends cs.store.env cs'.store.env ∧
    cs'.store.authority = cs.store.authority ∧ cs'.store.fuel = cs.store.fuel ∧
    id = cs.store.proofs.size ∧ id ≠ proofId ∧
    cs'.store.support id = cs.store.support proofId ∧
    (∃ row, cs'.store.proofs[id]? = some row ∧ row.rule = .publish name ∧ row.rule.isGrant = false) ∧
    (∀ (i : Nat) (r : ProofRow), cs.store.proofs[i]? = some r → cs'.store.proofs[i]? = some r) ∧
    (∀ (k : Name) (h : Nat), cs.store.lookupNamedProof k = some h → cs'.store.lookupNamedProof k = some h) ∧
    ∃ fuel' pf claim actual?,
      cs.store.terms[claimId]? = some claim ∧
      contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel false claim = .ok actual? ∧
      LabelLicense scheme name actual? ∧
      checkProof cs.store.env fuel' 0 [] [] pf claim = true ∧
      ((cs.store.env.lookupKnown? name = none ∧
          Admits cs.store.authority fuel' cs.store.env (.theorem_ name claim pf) cs'.store.env) ∨
       (∃ oldClaim req, cs.store.env.lookupKnown? name = some oldClaim ∧
          scheme.parseName name = some req ∧
          cs'.store.env = cs.store.env ∧ cs'.store.namedProofs = cs.store.namedProofs)) := by
  unfold publishLicensed at hok
  dsimp only at hok
  cases hcl : cs.store.terms[claimId]? <;> cases hp : cs.store.proofs[proofId]? <;>
    simp only [hcl, hp] at hok <;> try cases hok
  rename_i claim prow
  by_cases hcp : prow.context = emptyCtx ∧ checkProposition cs.store.env 0 [] claim = true
  · simp only [hcp, and_self, ↓reduceIte] at hok
    cases hn : checkNorm cs.store.env cs.store.fuel claim <;> simp only [hn] at hok <;> try cases hok
    rename_i normClaim
    by_cases heq : normClaim = prow.proposition
    · simp only [heq, ↓reduceIte] at hok
      subst heq
      cases hcid : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel false claim <;>
        simp only [hcid] at hok <;> try cases hok
      rename_i actual?
      by_cases hlic : labelLicensed scheme name actual? = true
      · simp only [hlic, ↓reduceIte] at hok
        have hlt : proofId < cs.store.proofs.size := (Array.getElem?_eq_some_iff.mp hp).1
        obtain ⟨_, fp, pf, hpf, hprov⟩ := hv.rowsSound proofId prow hp
        rw [hcp.1] at hprov
        let fuel' := max fp cs.store.fuel
        have hnorm' : MathdataKernel.normalize cs.store.env fuel' claim = some prow.proposition :=
          normalize_mono cs.store.env claim prow.proposition (Nat.le_max_right fp cs.store.fuel)
            ((checkNorm_ok_iff _ _ _ _).mp hn)
        have hprov' : inferProof cs.store.env fuel' 0 [] [] pf = some prow.proposition :=
          (proves_mono (Nat.le_max_left fp cs.store.fuel) hprov).infer
        have hchk : checkProof cs.store.env fuel' 0 [] [] pf claim = true := by
          simp [checkProof, checkNormalizedProof, hnorm', hprov']
        have hlicense := (labelLicensed_iff scheme name actual?).mp hlic
        cases hlk : cs.store.env.lookupKnown? name with
        | none =>
            simp only [hlk, Except.ok.injEq, Prod.mk.injEq] at hok
            rcases hok with ⟨rfl, rfl⟩
            have hadm : Admits cs.store.authority fuel' cs.store.env (.theorem_ name claim pf)
                (addKnown cs.store.env name claim) := .theorem_ hlk hcp.2 hchk
            have hext := EnvExtends.of_admits hadm
            have hwd' := hv.wellDeclared.of_admits hadm
            have hbase := valid_extend_env_store hv hwd' hext
            have hlookNew : (addKnown cs.store.env name claim).lookupKnown? name = some claim := by
              simp [addKnown, Environment.lookupKnown?, lookupKnownList?]
            have hnormNew : MathdataKernel.normalize (addKnown cs.store.env name claim) fuel'
                claim = some prow.proposition := by
              rw [hext.normalize_eq hv.wellDeclared
                (termSupport_subset_envSupport_of_checkProposition hcp.2)]
              exact hnorm'
            have hrowSound : RowSound (addKnown cs.store.env name claim)
                ⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩ := by
              refine ⟨contextSupported_nil _, fuel', .known name, ?_, .known hlookNew hnormNew⟩
              simpa [proofSupport, mem_envSupport_knownName] using
                (show ((addKnown cs.store.env name claim).lookupKnown? name).isSome by simp [hlookNew])
            have happ := valid_push_proof hbase
              ⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩
              (by simpa using hlt) hrowSound
            have hv' : ({ cs.store with
                env := addKnown cs.store.env name claim
                proofs := cs.store.proofs.push ⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩
                namedProofs := (name, cs.store.proofs.size) :: cs.store.namedProofs } : Store).Valid := by
              refine ⟨happ.wellDeclared, happ.contextsSupported, happ.parentsLt, ?_, happ.rowsSound⟩
              intro k h hk
              simp only [Store.lookupNamedProof, lookupNamedProofList] at hk
              by_cases hname : name = k
              · subst hname
                simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hk
                subst hk
                exact ⟨⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩, by simp, rfl, hlookNew⟩
              · simp only [beq_iff_eq, hname, ↓reduceIte] at hk
                exact happ.namedValid k h hk
            have hsupp : supportAux
                (cs.store.proofs.push ⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩)
                cs.store.proofs.size = supportAux cs.store.proofs proofId :=
              supportAux_push_single_parent cs.store.proofs _ proofId hlt rfl rfl
            refine ⟨hv', hext, rfl, rfl, rfl, Nat.ne_of_gt hlt, hsupp,
              ⟨⟨.publish name, emptyCtx, prow.proposition, claim, [proofId]⟩, by simp, rfl, rfl⟩, ?_, ?_,
              fuel', pf, claim, actual?, rfl, hcid, hlicense, hchk, Or.inl ⟨rfl, hadm⟩⟩
            · intro i r hr
              have hlti : i < cs.store.proofs.size := (Array.getElem?_eq_some_iff.mp hr).1
              rw [Array.getElem?_push_lt hlti, ← Array.getElem?_eq_getElem hlti]
              exact hr
            · intro k h hk
              have hne : name ≠ k := by
                rintro rfl
                obtain ⟨_, _, _, hlk'⟩ := hv.namedValid name h hk
                rw [hlk] at hlk'; cases hlk'
              simpa [Store.lookupNamedProof, lookupNamedProofList, beq_iff_eq, hne] using hk
        | some oldClaim =>
            simp only [hlk] at hok
            cases hparse : scheme.parseName name with
            | none => simp [hparse] at hok
            | some req =>
                simp only [hparse] at hok
                cases hconv : checkConv cs.store.env cs.store.fuel oldClaim claim with
                | error e => simp [hconv] at hok
                | ok convNorm =>
                    simp only [hconv, Except.ok.injEq, Prod.mk.injEq] at hok
                    rcases hok with ⟨rfl, rfl⟩
                    have hrowSound : RowSound cs.store.env
                        ⟨.publish name, emptyCtx, prow.proposition, oldClaim, [proofId]⟩ :=
                      ⟨contextSupported_nil _, fp, pf, hpf, hprov⟩
                    have hv' := valid_push_proof hv
                      ⟨.publish name, emptyCtx, prow.proposition, oldClaim, [proofId]⟩
                      (by simpa using hlt) hrowSound
                    have hsupp : supportAux
                        (cs.store.proofs.push ⟨.publish name, emptyCtx, prow.proposition, oldClaim, [proofId]⟩)
                        cs.store.proofs.size = supportAux cs.store.proofs proofId :=
                      supportAux_push_single_parent cs.store.proofs _ proofId hlt rfl rfl
                    refine ⟨hv', EnvExtends.refl _, rfl, rfl, rfl, Nat.ne_of_gt hlt, hsupp,
                      ⟨⟨.publish name, emptyCtx, prow.proposition, oldClaim, [proofId]⟩, by simp, rfl, rfl⟩,
                      ?_, fun _ _ hk => hk,
                      fuel', pf, claim, actual?, rfl, hcid, hlicense, hchk,
                      Or.inr ⟨oldClaim, req, rfl, rfl, rfl, rfl⟩⟩
                    intro i r hr
                    have hlti : i < cs.store.proofs.size := (Array.getElem?_eq_some_iff.mp hr).1
                    rw [Array.getElem?_push_lt hlti, ← Array.getElem?_eq_getElem hlti]
                    exact hr
      · simp only [hlic, Bool.false_eq_true, ↓reduceIte] at hok; cases hok
    · simp only [heq, ↓reduceIte] at hok; cases hok
  · simp only [hcp, ↓reduceIte] at hok; cases hok

/-- Collision safety without assuming hash injectivity: even if `contentId` of `claim`
collides with an already-known digest `name`, `publishLicensed` refuses whenever `claim`
is logically non-convertible (`checkConv = .error .refused`) to `oldClaim`. -/
theorem publishLicensed_collision_safe {Hash : Type} [DecidableEq Hash]
    {scheme : HashScheme Hash} {cs : ContentStore Hash} {name : Name} {claimId proofId : Nat}
    {claim oldClaim : Tm} {req : Hash}
    (hcl : cs.store.terms[claimId]? = some claim)
    (hlk : cs.store.env.lookupKnown? name = some oldClaim)
    (hparse : scheme.parseName name = some req)
    (hdiff : checkConv cs.store.env cs.store.fuel oldClaim claim = .error .refused) :
    publishLicensed scheme cs name claimId proofId = .error .refused ∨
      publishLicensed scheme cs name claimId proofId = .error .incomplete := by
  unfold publishLicensed
  dsimp only
  simp only [hcl]
  cases hp : cs.store.proofs[proofId]? with
  | none => exact Or.inl rfl
  | some prow =>
      by_cases hcp : prow.context = emptyCtx ∧ checkProposition cs.store.env 0 [] claim = true
      · simp only [hcp, and_self, ↓reduceIte]
        cases hn : checkNorm cs.store.env cs.store.fuel claim with
        | error e =>
            cases e with
            | refused => exact Or.inl rfl
            | incomplete => exact Or.inr rfl
            | disconnected =>
                unfold checkNorm at hn
                cases hnm : MathdataKernel.normalize cs.store.env cs.store.fuel claim <;> simp [hnm] at hn
        | ok normClaim =>
            by_cases heq : normClaim = prow.proposition
            · simp only [heq, ↓reduceIte]
              cases hcid : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel false claim with
              | error e =>
                  cases e with
                  | refused => exact Or.inl rfl
                  | incomplete => exact Or.inr rfl
                  | disconnected =>
                      exact (contentId_never_disconnected scheme cs.store.authority.profile
                        cs.liveDigests cs.store.fuel false claim hcid).elim
              | ok actual? =>
                  by_cases hlic : labelLicensed scheme name actual? = true
                  · simp [hlic, hlk, hparse, hdiff]
                  · simp [hlic]
            · simp [heq]
      · simp [hcp]

/-- Exact correspondence between local `Store.publishTheorem` and `.localName` `publishLicensed`
under `megalodonSHA256Scheme` (whenever `contentId` finishes within fuel). -/
theorem publishTheorem_implies_publishLicensed {cs : ContentStore Digest} {s' : Store}
    {name : Name} {claimId proofId id : Nat} {claim : Tm} {actual? : Option Digest}
    (hcl : cs.store.terms[claimId]? = some claim)
    (hcid : contentId megalodonSHA256Scheme cs.store.authority.profile cs.liveDigests cs.store.fuel
      false claim = .ok actual?)
    (hok : cs.store.publishTheorem name claimId proofId = .ok (s', id)) :
    publishLicensed megalodonSHA256Scheme cs name claimId proofId =
      .ok ({ cs with store := s' }, id) ∧
    LabelLicense megalodonSHA256Scheme name actual? := by
  unfold Store.publishTheorem at hok
  by_cases hguard : isContentHash name = false ∧ cs.store.env.lookupTerm? name = none ∧
      cs.store.env.lookupKnown? name = none
  · simp only [hguard, and_self, ↓reduceIte, hcl] at hok
    have hparse : megalodonSHA256Scheme.parseName name = none :=
      (decodeDigestPure?_eq_none_iff name).mpr hguard.1
    have hlic : labelLicensed megalodonSHA256Scheme name actual? = true := by
      simp [labelLicensed, hparse]
    cases hp : cs.store.proofs[proofId]? <;> simp only [hp] at hok <;> try cases hok
    rename_i prow
    by_cases hcp : prow.context = emptyCtx ∧ checkProposition cs.store.env 0 [] claim = true
    · simp only [hcp, and_self, ↓reduceIte] at hok
      cases hn : checkNorm cs.store.env cs.store.fuel claim <;> simp only [hn] at hok <;> try cases hok
      rename_i normClaim
      by_cases heq : normClaim = prow.proposition
      · simp only [heq, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        refine ⟨?_, .localName hparse⟩
        simp [publishLicensed, hcl, hp, hcp, hn, heq, hcid, hlic, hguard.2.2]
      · simp only [heq, ↓reduceIte] at hok; cases hok
    · simp only [hcp, ↓reduceIte] at hok; cases hok
  · simp only [hguard, ↓reduceIte] at hok; cases hok

/-! ## 7. Starting-manifest grant exclusivity across full interactive sessions -/

/-- Every `.grant` occurrence in `s.proofs` is explicitly authorized by `auth.known`. -/
def GrantsFromAuthority (auth : Authority) (s : Store) : Prop :=
  ∀ (i : Nat) (row : ProofRow), s.proofs[i]? = some row → row.rule.isGrant = true →
    ∃ name, row.rule = .grant name ∧ ⟨name, row.displayProp⟩ ∈ auth.known

private theorem grantsFromAuthority_admitItem {s s' : Store} {item : Item}
    (hg : GrantsFromAuthority s.authority s) (hok : s.admitItem item = .ok s') :
    GrantsFromAuthority s'.authority s' := by
  cases item with
  | parameter name tp =>
      dsimp only [Store.admitItem] at hok
      split at hok
      · cases Except.ok.inj hok; exact hg
      · cases hok
  | definition name tp body =>
      dsimp only [Store.admitItem] at hok
      split at hok
      · cases Except.ok.inj hok; exact hg
      · cases hok
  | conjecture prop =>
      dsimp only [Store.admitItem] at hok
      split at hok
      · cases Except.ok.inj hok; exact hg
      · cases hok
  | known name prop =>
      dsimp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupKnown? name = none ∧
          checkProposition s.env 0 [] prop = true ∧ ⟨name, prop⟩ ∈ s.authority.known
      · simp only [hc, and_self, ↓reduceIte] at hok
        cases hn : checkNorm s.env s.fuel prop with
        | error e => simp [hn] at hok
        | ok norm =>
            simp only [hn, Except.ok.injEq] at hok
            subst hok
            intro i row hr his
            by_cases hlt : i < s.proofs.size
            · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
              exact hg i row hr his
            · by_cases heq : i = s.proofs.size
              · subst heq
                rw [Array.getElem?_push_size] at hr
                cases Option.some.inj hr
                exact ⟨name, rfl, hc.2.2⟩
              · have hnone : (s.proofs.push ⟨.grant name, emptyCtx, norm, prop, []⟩)[i]? = none :=
                  Array.getElem?_eq_none (by simp; omega)
                rw [hnone] at hr; cases hr
      · simp only [hc, ↓reduceIte] at hok; cases hok
  | theorem_ name prop pf =>
      dsimp only [Store.admitItem] at hok
      by_cases hc : s.env.lookupKnown? name = none ∧ checkProposition s.env 0 [] prop = true
      · simp only [hc, and_self, ↓reduceIte] at hok
        cases hn : checkNorm s.env s.fuel prop with
        | error e => simp [hn] at hok
        | ok norm =>
            simp only [hn] at hok
            by_cases hinf : inferProof s.env s.fuel 0 [] [] pf = some norm
            · simp only [hinf, ↓reduceIte, Except.ok.injEq] at hok
              subst hok
              intro i row hr his
              by_cases hlt : i < s.proofs.size
              · rw [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
                exact hg i row hr his
              · by_cases heq : i = s.proofs.size
                · subst heq
                  rw [Array.getElem?_push_size] at hr
                  cases Option.some.inj hr
                  simp [ProofRule.isGrant] at his
                · have hnone : (s.proofs.push ⟨.publish name, emptyCtx, norm, prop, []⟩)[i]? = none :=
                    Array.getElem?_eq_none (by simp; omega)
                  rw [hnone] at hr; cases hr
            · simp only [hinf, ↓reduceIte] at hok; cases hok
      · simp only [hc, ↓reduceIte] at hok; cases hok

private theorem grantsFromAuthority_admitAll {s s' : Store} {items : List Item}
    (hg : GrantsFromAuthority s.authority s) (hok : s.admitAll items = .ok s') :
    GrantsFromAuthority s'.authority s' ∧ s'.authority = s.authority := by
  induction items generalizing s with
  | nil =>
      cases Except.ok.inj hok
      exact ⟨hg, rfl⟩
  | cons item rest ih =>
      unfold Store.admitAll at hok
      cases hstep : s.admitItem item with
      | error e => simp [hstep] at hok
      | ok mid =>
          simp only [hstep] at hok
          have hauth : mid.authority = s.authority := by
            cases item with
            | parameter _ _ =>
                dsimp only [Store.admitItem] at hstep
                split at hstep
                · cases Except.ok.inj hstep; rfl
                · cases hstep
            | definition _ _ _ =>
                dsimp only [Store.admitItem] at hstep
                split at hstep
                · cases Except.ok.inj hstep; rfl
                · cases hstep
            | known _ prop =>
                dsimp only [Store.admitItem] at hstep
                split at hstep
                · cases hn : checkNorm s.env s.fuel prop with
                  | error _ => simp [hn] at hstep
                  | ok _ => simp [hn] at hstep; subst hstep; rfl
                · cases hstep
            | theorem_ _ prop _ =>
                dsimp only [Store.admitItem] at hstep
                split at hstep
                · cases hn : checkNorm s.env s.fuel prop with
                  | error _ => simp [hn] at hstep
                  | ok _ =>
                      simp only [hn] at hstep
                      split at hstep
                      · cases Except.ok.inj hstep; rfl
                      · cases hstep
                · cases hstep
            | conjecture _ =>
                dsimp only [Store.admitItem] at hstep
                split at hstep
                · cases Except.ok.inj hstep; rfl
                · cases hstep
          obtain ⟨hg', hauth'⟩ := ih (grantsFromAuthority_admitItem hg hstep) hok
          exact ⟨hg', hauth'.trans hauth⟩

theorem loadManifest_grantsFromAuthority {m : HOTGManifest} {p : Profile} {items : List Item}
    {fuel : Nat} {s : Store} (hok : loadManifest m p items fuel = .ok s) :
    GrantsFromAuthority m.authority s ∧ s.authority = m.authority := by
  unfold loadManifest at hok
  by_cases hc : m.authority.profile = p ∧ m.imports = items
  · simp only [hc, and_self, ↓reduceIte] at hok
    have hg0 : GrantsFromAuthority (Store.empty m.authority m.initial fuel).authority
        (Store.empty m.authority m.initial fuel) := by
      intro _ _ hr; simp [Store.empty] at hr
    obtain ⟨hg', ha'⟩ := grantsFromAuthority_admitAll hg0 hok
    rw [ha'] at hg'
    exact ⟨hg', ha'⟩
  · simp only [hc, ↓reduceIte] at hok; cases hok

/-- Helper: every live `Op` inference issues a non-grant proof row (`isGrant = false`). -/
private theorem issue_preserves_grants {s s' : Store} {op : Op} {slots : List Slot} {id : Nat}
    (hok : issue s op slots = .ok (s', id)) :
    s'.authority = s.authority ∧
    ∀ (i : Nat) (r : ProofRow), s'.proofs[i]? = some r → r.rule.isGrant = true → s.proofs[i]? = some r := by
  -- Every branch of `issue` only pushes a single non-grant row onto `s.proofs`.
  have hpush : ∀ (row : ProofRow), row.rule.isGrant = false →
      ({ s with proofs := s.proofs.push row } : Store).authority = s.authority ∧
      ∀ (i : Nat) (r : ProofRow), (s.proofs.push row)[i]? = some r → r.rule.isGrant = true → s.proofs[i]? = some r := by
    intro row hng
    refine ⟨rfl, fun i r hr his => ?_⟩
    by_cases hlt : i < s.proofs.size
    · rwa [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
    · by_cases heq : i = s.proofs.size
      · subst heq
        rw [Array.getElem?_push_size] at hr
        cases Option.some.inj hr
        simp [hng] at his
      · have hnone : (s.proofs.push row)[i]? = none := Array.getElem?_eq_none (by simp; omega)
        rw [hnone] at hr; cases hr
  cases op <;> unfold issue at hok
  · -- hyp
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, idx⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> simp only [hc] at hok <;> try cases hok
      rename_i ctx
      cases hg : ctx.hypotheses[idx]? <;> simp only [hg] at hok <;> cases hok
      exact hpush _ rfl
    · cases hok
  · -- known
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, namedId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[namedId]? <;>
        simp only [hc, hp] at hok <;> try cases hok
      rename_i ctx nrow
      cases hpn : nrow.rule.publishedName? <;> simp only [hpn] at hok <;> try cases hok
      rename_i name
      by_cases hreg : s.lookupNamedProof name = some namedId
      · simp only [hreg, ↓reduceIte] at hok
        cases hlk : s.env.lookupKnown? name <;> simp only [hlk] at hok <;> try cases hok
        rename_i src
        cases hn : checkNorm s.env s.fuel src <;> simp only [hn] at hok <;> cases hok
        exact hpush _ rfl
      · simp only [hreg, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- termApp
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | ⟨⟨kc, argId⟩, rest3⟩; · cases hok
    cases kc <;> try cases hok
    rcases rest3 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
        cases ha : s.terms[argId]? <;> simp only [hc, hp, ha] at hok <;> try cases hok
      rename_i ctx prow arg
      by_cases hceq : prow.context = ctx
      · simp only [hceq, ↓reduceIte] at hok
        cases hprop : prow.proposition <;> simp only [hprop] at hok <;> try cases hok
        rename_i dom body
        by_cases hty : inferTerm s.env ctx.typeDepth ctx.terms arg = some dom
        · simp only [hty, ↓reduceIte] at hok
          cases hd : checkDeltaNorm s.env s.fuel arg <;> simp only [hd] at hok <;> try cases hok
          rename_i argNorm
          cases hn : checkNorm s.env s.fuel (Tm.instantiate argNorm body) <;>
            simp only [hn] at hok <;> cases hok
          exact hpush _ rfl
        · simp only [hty, ↓reduceIte] at hok; cases hok
      · simp only [hceq, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- proofApp
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | ⟨⟨kc, qId⟩, rest3⟩; · cases hok
    cases kc <;> try cases hok
    rcases rest3 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
        cases hq : s.proofs[qId]? <;> simp only [hc, hp, hq] at hok <;> try cases hok
      rename_i ctx prow qrow
      by_cases hceq : prow.context = ctx ∧ qrow.context = ctx
      · simp only [hceq, and_self, ↓reduceIte] at hok
        cases hprop : prow.proposition <;> simp only [hprop] at hok <;> try cases hok
        rename_i dom cod
        by_cases hqeq : qrow.proposition = dom
        · simp only [hqeq, ↓reduceIte] at hok
          cases Except.ok.inj hok
          exact hpush _ rfl
        · simp only [hqeq, ↓reduceIte] at hok; cases hok
      · simp only [hceq, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- termLam
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, tpId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | ⟨⟨kc, bodyId⟩, rest3⟩; · cases hok
    cases kc <;> try cases hok
    rcases rest3 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases ht : s.types[tpId]? <;>
        cases hb : s.proofs[bodyId]? <;> simp only [hc, ht, hb] at hok <;> try cases hok
      rename_i ctx tp brow
      by_cases hcond : tp.plainWellFormed ctx.typeDepth = true ∧ brow.context = ctx.termBinder tp
      · simp only [hcond, and_self, ↓reduceIte] at hok
        cases Except.ok.inj hok
        exact hpush _ rfl
      · simp only [hcond, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- proofLam
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, srcId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | ⟨⟨kc, bodyId⟩, rest3⟩; · cases hok
    cases kc <;> try cases hok
    rcases rest3 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hs : s.terms[srcId]? <;>
        cases hb : s.proofs[bodyId]? <;> simp only [hc, hs, hb] at hok <;> try cases hok
      rename_i ctx src brow
      by_cases hty : inferTerm s.env ctx.typeDepth ctx.terms src = some .prop
      · simp only [hty, ↓reduceIte] at hok
        cases hn : checkNorm s.env s.fuel src <;> simp only [hn] at hok <;> try cases hok
        rename_i norm
        by_cases hbc : brow.context = ctx.proofBinder norm
        · simp only [hbc, ↓reduceIte] at hok
          cases Except.ok.inj hok
          exact hpush _ rfl
        · simp only [hbc, ↓reduceIte] at hok; cases hok
      · simp only [hty, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- typeApp
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, pId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | ⟨⟨kc, tpId⟩, rest3⟩; · cases hok
    cases kc <;> try cases hok
    rcases rest3 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hp : s.proofs[pId]? <;>
        cases ht : s.types[tpId]? <;> simp only [hc, hp, ht] at hok <;> try cases hok
      rename_i ctx prow tp
      by_cases hcond : prow.context = ctx ∧ tp.plainWellFormed ctx.typeDepth = true
      · simp only [hcond, and_self, ↓reduceIte] at hok
        cases hprop : prow.proposition <;> simp only [hprop] at hok <;> cases hok
        exact hpush _ rfl
      · simp only [hcond, ↓reduceIte] at hok; cases hok
    · cases hok
  · -- typeLam
    rcases slots with _ | ⟨⟨ka, ctxId⟩, rest⟩; · cases hok
    cases ka <;> try cases hok
    rcases rest with _ | ⟨⟨kb, bodyId⟩, rest2⟩; · cases hok
    cases kb <;> try cases hok
    rcases rest2 with _ | _; ·
      cases hc : s.contexts[ctxId]? <;> cases hb : s.proofs[bodyId]? <;>
        simp only [hc, hb] at hok <;> try cases hok
      rename_i ctx brow
      by_cases hcond : ctx.terms = [] ∧ ctx.hypotheses = [] ∧ brow.context = ctx.typeBinder
      · simp only [hcond, and_self, ↓reduceIte] at hok
        cases Except.ok.inj hok
        exact hpush _ rfl
      · simp only [hcond, ↓reduceIte] at hok; cases hok
    · cases hok

/-- Arbitrary interactive session trace over syntax interning, context builders,
mixed-view `LiveGuestViews.invoke` inferences, and content-licensed `DEFINE` / `PUBLISH`. -/
inductive ContentSessionRun {Hash : Type} [DecidableEq Hash] (scheme : HashScheme Hash) :
    ContentStore Hash → ContentStore Hash → Prop where
  | refl (cs : ContentStore Hash) : ContentSessionRun scheme cs cs
  | internType {cs cs' : ContentStore Hash} (tp : Tp) :
      ContentSessionRun scheme { cs with store := (cs.store.internType tp).1 } cs' →
      ContentSessionRun scheme cs cs'
  | internTerm {cs cs' : ContentStore Hash} (tm : Tm) :
      ContentSessionRun scheme { cs with store := (cs.store.internTerm tm).1 } cs' →
      ContentSessionRun scheme cs cs'
  | bindTerm {cs cs' : ContentStore Hash} {mid : Store} {ctxId tpId outId : Nat} :
      cs.store.bindTerm ctxId tpId = .ok (mid, outId) →
      ContentSessionRun scheme { cs with store := mid } cs' →
      ContentSessionRun scheme cs cs'
  | bindType {cs cs' : ContentStore Hash} {mid : Store} {ctxId outId : Nat} :
      cs.store.bindType ctxId = .ok (mid, outId) →
      ContentSessionRun scheme { cs with store := mid } cs' →
      ContentSessionRun scheme cs cs'
  | assumeProp {cs cs' : ContentStore Hash} {mid : Store} {ctxId tmId outId : Nat} :
      cs.store.assumeProp ctxId tmId = .ok (mid, outId) →
      ContentSessionRun scheme { cs with store := mid } cs' →
      ContentSessionRun scheme cs cs'
  | infer {cs cs' : ContentStore Hash} {mid : Store} {v : View} {op : Op}
      {slots : List Slot} {id : Nat} :
      LiveGuestViews.invoke machine cs.store v op slots = .ok (mid, id) →
      ContentSessionRun scheme { cs with store := mid } cs' →
      ContentSessionRun scheme cs cs'
  | define {cs mid cs' : ContentStore Hash} {name : Name} {srcId outId : Nat} :
      defineLicensed scheme cs name srcId = .ok (mid, outId) →
      ContentSessionRun scheme mid cs' →
      ContentSessionRun scheme cs cs'
  | publish {cs mid cs' : ContentStore Hash} {name : Name} {claimId proofId id : Nat} :
      publishLicensed scheme cs name claimId proofId = .ok (mid, id) →
      ContentSessionRun scheme mid cs' →
      ContentSessionRun scheme cs cs'

private theorem contentSessionRun_preserves {Hash : Type} [DecidableEq Hash]
    {scheme : HashScheme Hash} {cs₀ cs : ContentStore Hash}
    (hrun : ContentSessionRun scheme cs₀ cs) (hv₀ : cs₀.Valid) :
    cs.Valid ∧ cs.store.authority = cs₀.store.authority ∧
    ∀ (i : Nat) (r : ProofRow), cs.store.proofs[i]? = some r → r.rule.isGrant = true →
      cs₀.store.proofs[i]? = some r := by
  induction hrun with
  | refl _ => exact ⟨hv₀, rfl, fun _ _ hr _ => hr⟩
  | internType tp _ ih =>
      obtain ⟨hv, ha, hgr⟩ := ih (hv₀.internType tp)
      exact ⟨hv, ha, hgr⟩
  | internTerm tm _ ih =>
      obtain ⟨hv, ha, hgr⟩ := ih (hv₀.internTerm tm)
      exact ⟨hv, ha, hgr⟩
  | @bindTerm cs cs' mid ctxId tpId outId hb _ ih =>
      have hmid : mid.authority = cs.store.authority ∧ mid.proofs = cs.store.proofs := by
        unfold Store.bindTerm at hb
        cases h1 : cs.store.contexts[ctxId]? <;> cases h2 : cs.store.types[tpId]? <;>
          simp only [h1, h2] at hb <;> try cases hb
        split at hb
        · simp only [Store.internContext, Except.ok.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
        · cases hb
      obtain ⟨hv, ha, hgr⟩ := ih (hv₀.bindTerm hb)
      exact ⟨hv, ha.trans hmid.1, fun i r hr his => hmid.2 ▸ hgr i r hr his⟩
  | @bindType cs cs' mid ctxId outId hb _ ih =>
      have hmid : mid.authority = cs.store.authority ∧ mid.proofs = cs.store.proofs := by
        unfold Store.bindType at hb
        cases h1 : cs.store.contexts[ctxId]? <;> simp only [h1] at hb <;> try cases hb
        split at hb
        · simp only [Store.internContext, Except.ok.injEq, Prod.mk.injEq] at hb
          rcases hb with ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
        · cases hb
      obtain ⟨hv, ha, hgr⟩ := ih (hv₀.bindType hb)
      exact ⟨hv, ha.trans hmid.1, fun i r hr his => hmid.2 ▸ hgr i r hr his⟩
  | @assumeProp cs cs' mid ctxId tmId outId haStep _ ih =>
      have hmid : mid.authority = cs.store.authority ∧ mid.proofs = cs.store.proofs := by
        unfold Store.assumeProp at haStep
        cases h1 : cs.store.contexts[ctxId]? <;> cases h2 : cs.store.terms[tmId]? <;>
          simp only [h1, h2] at haStep <;> try cases haStep
        rename_i ctx tm
        split at haStep
        · cases hn : checkNorm cs.store.env cs.store.fuel tm with
          | error _ => simp [hn] at haStep
          | ok norm =>
              simp only [hn, Store.internContext, Except.ok.injEq, Prod.mk.injEq] at haStep
              rcases haStep with ⟨rfl, _⟩; exact ⟨rfl, rfl⟩
        · cases haStep
      obtain ⟨hv, ha, hgr⟩ := ih (hv₀.assumeProp haStep)
      exact ⟨hv, ha.trans hmid.1, fun i r hr his => hmid.2 ▸ hgr i r hr his⟩
  | @infer cs cs' mid v op slots id hinv _ ih =>
      have hdirect : issue cs.store op slots = .ok (mid, id) := by
        rw [view_triangle] at hinv
        unfold LiveGuestViews.direct at hinv
        split at hinv
        · exact hinv
        · cases hinv
      obtain ⟨ha1, hgr1⟩ := issue_preserves_grants hdirect
      obtain ⟨hv, ha, hgr⟩ := ih (invoke_valid hv₀ hinv).1
      exact ⟨hv, ha.trans ha1, fun i r hr his => hgr1 i r (hgr i r hr his) his⟩
  | @define cs mid cs' name srcId outId hdef _ ih =>
      obtain ⟨hvm, _, hpr, _, _⟩ := defineLicensed_valid hv₀ hdef
      have ha1 : mid.store.authority = cs.store.authority := by
        unfold defineLicensed at hdef
        dsimp only at hdef
        split at hdef
        · cases hs : cs.store.terms[srcId]? <;> simp only [hs] at hdef <;> try cases hdef
          rename_i src
          cases hty : inferTerm cs.store.env 0 [] src <;> simp only [hty] at hdef <;> try cases hdef
          split at hdef
          · cases hn : checkTmNorm cs.store.fuel src <;> simp only [hn] at hdef <;> try cases hdef
            split at hdef
            · cases hc : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel true src <;>
                simp only [hc] at hdef <;> try cases hdef
              split at hdef
              · simp only [Store.internTerm, Except.ok.injEq, Prod.mk.injEq] at hdef
                rcases hdef with ⟨rfl, _⟩; rfl
              · cases hdef
            · cases hdef
          · cases hdef
        · cases hdef
      obtain ⟨hv, ha, hgr⟩ := ih hvm
      exact ⟨hv, ha.trans ha1, fun i r hr his => hpr ▸ hgr i r hr his⟩
  | @publish cs mid cs' name claimId proofId id hpub _ ih =>
      obtain ⟨hvm, _, ha1, _, hid, _, _, ⟨newRow, hnewGet, _, hnewNg⟩, _, _, _⟩ :=
        publishLicensed_valid hv₀ hpub
      have hgr1 : ∀ (i : Nat) (r : ProofRow), mid.store.proofs[i]? = some r → r.rule.isGrant = true →
          cs.store.proofs[i]? = some r := by
        intro i r hr his
        unfold publishLicensed at hpub
        dsimp only at hpub
        cases hcl : cs.store.terms[claimId]? <;> cases hp : cs.store.proofs[proofId]? <;>
          simp only [hcl, hp] at hpub <;> try cases hpub
        rename_i claim prow
        split at hpub <;> try cases hpub
        cases hn : checkNorm cs.store.env cs.store.fuel claim <;> simp only [hn] at hpub <;> try cases hpub
        rename_i normClaim
        split at hpub <;> try cases hpub
        cases hc : contentId scheme cs.store.authority.profile cs.liveDigests cs.store.fuel false claim <;>
          simp only [hc] at hpub <;> try cases hpub
        split at hpub <;> try cases hpub
        cases hlk : cs.store.env.lookupKnown? name with
        | none =>
            simp only [hlk, Except.ok.injEq, Prod.mk.injEq] at hpub
            rcases hpub with ⟨rfl, rfl⟩
            by_cases hlt : i < cs.store.proofs.size
            · rwa [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
            · by_cases heq : i = cs.store.proofs.size
              · subst heq; rw [Array.getElem?_push_size] at hr; cases Option.some.inj hr; simp [ProofRule.isGrant] at his
              · have hnone : (cs.store.proofs.push ⟨.publish name, emptyCtx, normClaim, claim, [proofId]⟩)[i]? = none :=
                  Array.getElem?_eq_none (by simp; omega)
                rw [hnone] at hr; cases hr
        | some oldClaim =>
            simp only [hlk] at hpub
            cases hparse : scheme.parseName name <;> simp only [hparse] at hpub <;> try cases hpub
            cases hconv : checkConv cs.store.env cs.store.fuel oldClaim claim with
            | error _ => simp [hconv] at hpub
            | ok _ =>
                simp only [hconv, Except.ok.injEq, Prod.mk.injEq] at hpub
                rcases hpub with ⟨rfl, rfl⟩
                by_cases hlt : i < cs.store.proofs.size
                · rwa [Array.getElem?_push_lt hlt, ← Array.getElem?_eq_getElem hlt] at hr
                · by_cases heq : i = cs.store.proofs.size
                  · subst heq; rw [Array.getElem?_push_size] at hr; cases Option.some.inj hr; simp [ProofRule.isGrant] at his
                  · have hnone : (cs.store.proofs.push ⟨.publish name, emptyCtx, normClaim, oldClaim, [proofId]⟩)[i]? = none :=
                      Array.getElem?_eq_none (by simp; omega)
                    rw [hnone] at hr; cases hr
      obtain ⟨hv, ha, hgr⟩ := ih hvm
      exact ⟨hv, ha.trans ha1, fun i r hr his => hgr1 i r (hgr i r hr his) his⟩

/-- **Main authority-exclusivity theorem:** Starting from any authenticated
`HOTGManifest`, across any interactive session combining syntax interning,
mixed-view `LiveGuestViews.invoke` inferences, self-certifying or local
`defineLicensed`, and self-certifying or local `publishLicensed`:
1. `cs.store.Valid` holds;
2. Every `.grant` occurrence in `cs.store.proofs` existed in the starting manifest
   store `s₀` and is explicitly authorized by `m.authority.known`;
3. Every handle in `cs.store.support id` is an authorized starting-manifest grant. -/
theorem grant_origin_exclusivity {Hash : Type} [DecidableEq Hash] {scheme : HashScheme Hash}
    {m : HOTGManifest} {p : Profile} {items : List Item} {fuel : Nat} {s₀ : Store}
    {cs : ContentStore Hash}
    (hinit : EnvWellDeclared m.initial)
    (hload : loadManifest m p items fuel = .ok s₀)
    (hrun : ContentSessionRun scheme (ContentStore.ofStore s₀) cs) :
    cs.Valid ∧
    GrantsFromAuthority m.authority cs.store ∧
    (∀ (i : Nat) (r : ProofRow), cs.store.proofs[i]? = some r → r.rule.isGrant = true → s₀.proofs[i]? = some r) ∧
    (∀ (id g : Nat), g ∈ cs.store.support id →
      ∃ r name, s₀.proofs[g]? = some r ∧ r.rule = .grant name ∧
        ⟨name, r.displayProp⟩ ∈ m.authority.known) := by
  have hv₀ := (loadManifest_valid hinit hload).2.2.2
  obtain ⟨hg₀, _⟩ := loadManifest_grantsFromAuthority hload
  obtain ⟨hv, _, hgr⟩ := contentSessionRun_preserves hrun hv₀
  refine ⟨hv, ?_, hgr, ?_⟩
  · intro i r hr his
    exact hg₀ i r (hgr i r hr his) his
  · intro id g hmem
    obtain ⟨r, hr, his⟩ := cs.store.support_only_grants id g hmem
    have hr₀ := hgr g r hr his
    obtain ⟨name, hrule, hauth⟩ := hg₀ g r hr₀ his
    exact ⟨r, name, hr₀, hrule, hauth⟩

/-! ## 8. Exact native SHA-256 framing proofs & executable stock hash canaries -/

/-- Exact `seo_tp` bit-level type serialization proofs for the Egal HOTG types. -/
theorem egal_typeBytes_exact :
    typeBytes? setTp = some (ByteArray.mk #[2]) ∧
    typeBytes? inTp = some (ByteArray.mk #[8, 8, 1]) ∧
    typeBytes? univOfTp = some (ByteArray.mk #[8, 2]) ∧
    typeBytes? choiceTp = some (ByteArray.mk #[135, 65, 3]) := by
  decide

def subqHash : Name :=
  "8a8e36b858cd07fc5e5f164d8075dc68a88221ed1e4c9f28dac4a6fdb2172e87"

def subqReflHash : Name :=
  "8cc027a87882f9d68d5bb3a254ca44809bb1f7acc0d6ad2ed1d5aa7f040b3422"

def emptyInUnivHash : Name :=
  "ccc5a942b14458bd884a627fe3eb69c356ceedc4524f41adb2796051c45ce8f4"

def forgedZeroHash : Name :=
  "0000000000000000000000000000000000000000000000000000000000000000"

def subqBodySrc : Tm :=
  .lam setTp (.lam setTp (.all setTp
    (.imp (.app (.app (.named inHash) (.db 0)) (.db 2))
          (.app (.app (.named inHash) (.db 0)) (.db 1)))))

def subqReflClaimSrc : Tm :=
  .all setTp (.app (.app (.named subqHash) (.db 0)) (.db 0))

-- Executable SHA-256 stock canaries matching `tcalc/mg_content.inc`, `tcalc/tc_sha256.h`,
-- `tcalc/mg-controls/live/egal-universe.sexpr`, and `examples/tcalc_hotg_checked_source.mg`.
#guard contentId megalodonSHA256Scheme .egal [] 16 true (.prim 1) ==
  .ok (decodeDigestPure? inHash)
#guard contentId megalodonSHA256Scheme .egal [] 16 true (.prim 2) ==
  .ok (decodeDigestPure? emptyHash)
#guard contentId megalodonSHA256Scheme .egal [] 16 true (.prim 6) ==
  .ok (decodeDigestPure? univOfHash)
#guard contentId megalodonSHA256Scheme .egal [] 16 true subqBodySrc ==
  .ok (decodeDigestPure? subqHash)
#guard contentId megalodonSHA256Scheme .egal [] 16 false subqReflClaimSrc ==
  .ok (decodeDigestPure? subqReflHash)
#guard contentId megalodonSHA256Scheme .egal [] 16 false emptyInUnivOfEmpty ==
  .ok (decodeDigestPure? emptyInUnivHash)
-- Local-alias `liveDigests` propagation canary: `"my_empty"` bound to `emptyHash`
-- produces the exact same theorem content hash as `Empty`.
#guard
  (match decodeDigestPure? emptyHash with
   | some d =>
       contentId megalodonSHA256Scheme .egal [("my_empty", d)] 16 false
         (.app (.app (.named inHash) (.named "my_empty"))
               (.app (.named univOfHash) (.named emptyHash))) ==
         .ok (decodeDigestPure? emptyInUnivHash)
   | none => false)
-- Forged hash mismatch canary on `megalodonSHA256Scheme`:
#guard labelLicensed megalodonSHA256Scheme forgedZeroHash (decodeDigestPure? inHash) == false
#guard labelLicensed megalodonSHA256Scheme inHash (decodeDigestPure? inHash) == true
-- Special polymorphic `neq` HF vs Egal distinction canary:
#guard
  expandSpecial megalodonSHA256Scheme .hf []
    (.typeApp (.named "7966a66a9bb198103c2a540ccd5ebebdff33c10843cc10eebfc98715e142989c") setTp) !=
  expandSpecial megalodonSHA256Scheme .egal []
    (.typeApp (.named "7966a66a9bb198103c2a540ccd5ebebdff33c10843cc10eebfc98715e142989c") setTp)

/-! ## 9. Kernel-proved positive & negative controls (transparent & colliding schemes) -/

/-- Transparent structural hash carrier for kernel-decidable positive/negative controls
(uses the exact same `PublicationHashRoot.termRoot?` tags `64` and `96..104`). -/
inductive SymDigest where
  | prim1 | prim2 | prim6 | subq | subqRefl | emptyInUniv | univOfIn | forged
  | int32 (v : UInt32)
  | tp (t : Tp)
  | pair (l r : SymDigest)
  | tag (t : UInt32) (h : SymDigest)
  deriving DecidableEq, Repr

def symParseName : Name → Option SymDigest
  | "73c9efe869770ab42f7cde0b33fe26bbc3e2bd157dad141c0c27d1e7348d60f5" =>
      some (.tag 96 (.int32 1))
  | "e2a83319facad3a3d8ff453f4ef821d9da495e56a623695546bb7d7ac333f3fe" =>
      some (.tag 96 (.int32 2))
  | "5a50bfe3a33a99c34615616f54f10cc2df28717bcf140147a4c61b78529a8e94" =>
      some (.tag 96 (.int32 6))
  | "0000000000000000000000000000000000000000000000000000000000000000" =>
      some .forged
  | "ccc5a942b14458bd884a627fe3eb69c356ceedc4524f41adb2796051c45ce8f4" =>
      some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                           (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))
  | _ => none

def symScheme : HashScheme SymDigest where
  ops :=
    { hashInt32 := .int32
      hashPair := .pair
      hashTag := fun h t => .tag t h
      typeRoot? := fun ty => some (.tag 64 (.tp ty))
      namedRoot? := symParseName }
  parseName := symParseName
  named_eq := rfl
  specialEx := none
  specialEq := none
  specialNeq := none

/-- Positive control 1: In an unpinned empty Egal store (zero grants, `known := []`),
self-certifying `defineLicensed` admits `In` under its exact content hash with zero
grants added, whereas a forged 64-hex hash is refused. -/
theorem selfCertifying_define_unpinned_and_forged_refused :
    let emptyAuth : Authority := { profile := .egal, parameters := [], known := [] }
    let base : Store := (Store.empty emptyAuth egalInitialEnv 16).internTerm (.prim 1) |>.1
    let cs0 : ContentStore SymDigest := ContentStore.ofStore base
    (∃ cs1 outId,
      defineLicensed symScheme cs0 inHash 0 = .ok (cs1, outId) ∧
      cs1.Valid ∧
      cs1.store.proofs = #[] ∧
      cs1.liveDigests = [(inHash, .tag 96 (.int32 1))] ∧
      GrantsFromAuthority emptyAuth cs1.store) ∧
    defineLicensed symScheme cs0 forgedZeroHash 0 = .error .refused := by
  let emptyAuth : Authority := { profile := .egal, parameters := [], known := [] }
  let base : Store := { Store.empty emptyAuth egalInitialEnv 16 with terms := #[.prim 1] }
  have hbaseEq : (Store.empty emptyAuth egalInitialEnv 16).internTerm (.prim 1) = (base, 0) := by
    decide
  have hbaseValid : base.Valid := by
    have hv := (Store.Valid.egalEmpty (auth := emptyAuth) (fuel := 16)).internTerm (.prim 1)
    rwa [hbaseEq] at hv
  let cs0 : ContentStore SymDigest := ContentStore.ofStore base
  let expectedEnv := addTerm egalInitialEnv ⟨inHash, inTp, some (.prim 1)⟩
  let expectedStore : Store :=
    { base with env := expectedEnv, terms := #[.prim 1, .named inHash] }
  let expectedCS : ContentStore SymDigest :=
    { store := expectedStore, liveDigests := [(inHash, .tag 96 (.int32 1))] }
  have hdef : defineLicensed symScheme cs0 inHash 0 = .ok (expectedCS, 1) := by decide
  have hforged : defineLicensed symScheme cs0 forgedZeroHash 0 = .error .refused := by decide
  obtain ⟨hv1, _, hpr1, _, _⟩ := defineLicensed_valid (cs := cs0) hbaseValid hdef
  have hgr1 : GrantsFromAuthority emptyAuth expectedStore := by
    intro i r hr _; simp [expectedStore, base, Store.empty] at hr
  dsimp only
  rw [hbaseEq]
  exact ⟨⟨expectedCS, 1, hdef, hv1, hpr1, rfl, hgr1⟩, hforged⟩

/-- Positive control 2: Local `defineLicensed "my_empty"` records `liveDigests` so a
later self-certifying definition referencing `"my_empty"` computes the exact same
content digest as `Empty`, whereas an opaque non-hash parameter is unrepresentable
under a content hash yet accepted under a local name. -/
theorem liveDigests_propagation_and_opaque_param_boundary :
    let emptyAuth : Authority := { profile := .egal, parameters := [("opaque_p", setTp)], known := [] }
    let base : Store := { Store.empty emptyAuth egalInitialEnv 16 with terms := #[.prim 2] }
    let cs0 : ContentStore SymDigest := ContentStore.ofStore base
    (∃ cs1 outId,
      defineLicensed symScheme cs0 "my_empty" 0 = .ok (cs1, outId) ∧
      cs1.liveDigests = [("my_empty", .tag 96 (.int32 2))] ∧
      contentId symScheme .egal cs1.liveDigests 16 true (.named "my_empty") =
        .ok (some (.tag 96 (.int32 2)))) ∧
    (let envOp := addTerm egalInitialEnv ⟨"opaque_p", setTp, none⟩
     let sOp : Store := { Store.empty emptyAuth envOp 16 with terms := #[.named "opaque_p"] }
     let csOp : ContentStore SymDigest := ContentStore.ofStore sOp
     defineLicensed symScheme csOp emptyHash 0 = .error .refused ∧
     ∃ csLocal outId, defineLicensed symScheme csOp "alias_p" 0 = .ok (csLocal, outId)) := by
  let emptyAuth : Authority := { profile := .egal, parameters := [("opaque_p", setTp)], known := [] }
  let base : Store := { Store.empty emptyAuth egalInitialEnv 16 with terms := #[.prim 2] }
  let cs0 : ContentStore SymDigest := ContentStore.ofStore base
  let s1 : Store :=
    { base with
      env := addTerm egalInitialEnv ⟨"my_empty", emptyTp, some (.prim 2)⟩
      terms := #[.prim 2, .named "my_empty"] }
  let cs1 : ContentStore SymDigest :=
    { store := s1, liveDigests := [("my_empty", .tag 96 (.int32 2))] }
  have hdef1 : defineLicensed symScheme cs0 "my_empty" 0 = .ok (cs1, 1) := by decide
  have hcid1 : contentId symScheme .egal cs1.liveDigests 16 true (.named "my_empty") =
      .ok (some (.tag 96 (.int32 2))) := by decide
  let envOp := addTerm egalInitialEnv ⟨"opaque_p", setTp, none⟩
  let sOp : Store := { Store.empty emptyAuth envOp 16 with terms := #[.named "opaque_p"] }
  let csOp : ContentStore SymDigest := ContentStore.ofStore sOp
  let sLoc : Store :=
    { sOp with
      env := addTerm envOp ⟨"alias_p", setTp, some (.named "opaque_p")⟩
      terms := #[.named "opaque_p", .named "alias_p"] }
  let csLoc : ContentStore SymDigest := { store := sLoc, liveDigests := [] }
  have hrefOp : defineLicensed symScheme csOp emptyHash 0 = .error .refused := by decide
  have hokLoc : defineLicensed symScheme csOp "alias_p" 0 = .ok (csLoc, 1) := by decide
  exact ⟨⟨cs1, 1, hdef1, rfl, hcid1⟩, hrefOp, ⟨csLoc, 1, hokLoc⟩⟩

/-- Positive control 3: On the pinned `egal-universe` store `s3` (where grant `0` is
`UnivOf_In` and handle `2` proves `Empty ∈ UnivOf Empty`), self-certifying
`publishLicensed` under `emptyInUnivHash` succeeds (`handle 3 ≠ 2`, `isGrant = false`,
`SUPPORT = [0]`), and a second self-certifying `publishLicensed` under the SAME hash
issues distinct handle `4 ≠ 3` while preserving the first binding and grant `0`.
Forged hash `forgedZeroHash` is refused. -/
theorem selfCertifying_publish_and_repeat_preserve_grant_support :
    let cs3 : ContentStore SymDigest := ContentStore.ofStore s3
    (∃ cs4 cs5,
      publishLicensed symScheme cs3 emptyInUnivHash 1 2 = .ok (cs4, 3) ∧
      cs4.Valid ∧
      cs4.store.support 3 = [0] ∧
      cs4.store.ports 3 = some (.publish emptyInUnivHash, [2]) ∧
      publishLicensed symScheme cs4 emptyInUnivHash 1 2 = .ok (cs5, 4) ∧
      cs5.Valid ∧
      cs5.store.support 4 = [0] ∧
      cs5.store.lookupNamedProof emptyInUnivHash = some 3 ∧
      cs5.store.lookupNamedProof univOfInHash = some 0 ∧
      GrantsFromAuthority egalUniverseAuthority cs5.store) ∧
    publishLicensed symScheme cs3 forgedZeroHash 1 2 = .error .refused := by
  let cs3 : ContentStore SymDigest := ContentStore.ofStore s3
  have hnorm : checkNorm env0 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm := by
    refine (checkNorm_ok_iff _ _ _ _).mpr ?_
    simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
      env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
      Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]
  have hchk : checkProposition env0 0 [] emptyInUnivOfEmpty = true := by decide
  have hcid : contentId symScheme .egal [] 16 false emptyInUnivOfEmpty =
      .ok (some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                                (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))) := by
    decide
  have hlic : labelLicensed symScheme emptyInUnivHash
      (some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                            (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))) = true := by
    decide
  have hlicForged : labelLicensed symScheme forgedZeroHash
      (some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                            (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))) = false := by
    decide
  have hlk3 : env0.lookupKnown? emptyInUnivHash = none := by decide
  let row3H : ProofRow := ⟨.publish emptyInUnivHash, emptyCtx, emptyInUnivNorm, emptyInUnivOfEmpty, [2]⟩
  let s4H : Store :=
    { s3 with
      env := addKnown env0 emptyInUnivHash emptyInUnivOfEmpty
      proofs := #[row0, row1, row2, row3H]
      namedProofs := [(emptyInUnivHash, 3), (univOfInHash, 0)] }
  let cs4 : ContentStore SymDigest := { store := s4H, liveDigests := [] }
  have hpub1 : publishLicensed symScheme cs3 emptyInUnivHash 1 2 = .ok (cs4, 3) := by
    have ht : s3.terms[1]? = some emptyInUnivOfEmpty := rfl
    have hp : s3.proofs[2]? = some row2 := rfl
    simp only [publishLicensed, cs3, ContentStore.ofStore, ht, hp, row2,
      show s3.env = env0 from rfl, show s3.fuel = 16 from rfl,
      show s3.authority.profile = .egal from rfl,
      hchk, and_self, ↓reduceIte, hnorm, hcid, hlic, hlk3]
    rfl
  have hforged : publishLicensed symScheme cs3 forgedZeroHash 1 2 = .error .refused := by
    have ht : s3.terms[1]? = some emptyInUnivOfEmpty := rfl
    have hp : s3.proofs[2]? = some row2 := rfl
    simp only [publishLicensed, cs3, ContentStore.ofStore, ht, hp, row2,
      show s3.env = env0 from rfl, show s3.fuel = 16 from rfl,
      show s3.authority.profile = .egal from rfl,
      hchk, and_self, ↓reduceIte, hnorm, hcid, hlicForged]
    rfl
  obtain ⟨hv4, _, _, _, _, _, hsupp4, _, _, _, _⟩ := publishLicensed_valid (cs := cs3) s3_valid hpub1
  have hs3supp : s3.support 2 = [0] := s2_ports_support_and_prop.2.2.2.1
  have hsupp4' : s4H.support 3 = [0] := hsupp4.trans hs3supp
  -- Second self-certifying publish under the SAME content hash:
  have hnorm4 : checkNorm s4H.env 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm := by
    refine (checkNorm_ok_iff _ _ _ _).mpr ?_
    simp [s4H, MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
      env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
      Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]
  have hchk4 : checkProposition s4H.env 0 [] emptyInUnivOfEmpty = true := by decide
  have hlk4 : s4H.env.lookupKnown? emptyInUnivHash = some emptyInUnivOfEmpty := by decide
  have hparse4 : symScheme.parseName emptyInUnivHash =
      some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                           (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2)))))) := rfl
  have hconv4 : checkConv s4H.env 16 emptyInUnivOfEmpty emptyInUnivOfEmpty = .ok emptyInUnivNorm := by
    have hnm := (checkNorm_ok_iff _ _ _ _).mp hnorm4
    exact (checkConv_ok_iff _ _ _ _ _).mpr ⟨hnm, hnm⟩
  let s5H : Store := { s4H with proofs := #[row0, row1, row2, row3H, row3H] }
  let cs5 : ContentStore SymDigest := { store := s5H, liveDigests := [] }
  have hpub2 : publishLicensed symScheme cs4 emptyInUnivHash 1 2 = .ok (cs5, 4) := by
    have ht : s4H.terms[1]? = some emptyInUnivOfEmpty := rfl
    have hp : s4H.proofs[2]? = some row2 := rfl
    simp only [publishLicensed, cs4, ht, hp, row2,
      show s4H.fuel = 16 from rfl, show s4H.authority.profile = .egal from rfl,
      hchk4, and_self, ↓reduceIte, hnorm4, hcid, hlic, hlk4, hparse4, hconv4]
    rfl
  obtain ⟨hv5, _, _, _, _, _, hsupp5, _, _, _, _⟩ := publishLicensed_valid hv4 hpub2
  have hsupp5' : s5H.support 4 = [0] := by
    have hs4_2 : s4H.support 2 = [0] := by
      have hlt := supportAux_push_lt s3.proofs row3H 2 (by decide)
      exact hlt.trans hs3supp
    exact hsupp5.trans hs4_2
  have hgr5 : GrantsFromAuthority egalUniverseAuthority s5H := by
    intro i r hr his
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ 5 ≤ i := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | hge
    · simp only [s5H, List.getElem?_toArray] at hr
      cases Option.some.inj hr
      exact ⟨univOfInHash, rfl, by simp [row0, egalUniverseAuthority]⟩
    · simp only [s5H, List.getElem?_toArray] at hr; cases Option.some.inj hr; simp [row1, ProofRule.isGrant] at his
    · simp only [s5H, List.getElem?_toArray] at hr; cases Option.some.inj hr; simp [row2, ProofRule.isGrant] at his
    · simp only [s5H, List.getElem?_toArray] at hr; cases Option.some.inj hr; simp [row3H, ProofRule.isGrant] at his
    · simp only [s5H, List.getElem?_toArray] at hr; cases Option.some.inj hr; simp [row3H, ProofRule.isGrant] at his
    · have hnone : s5H.proofs[i]? = none := Array.getElem?_eq_none (by simp [s5H]; omega)
      rw [hnone] at hr; cases hr
  exact ⟨⟨cs4, cs5, hpub1, hv4, hsupp4', by decide, hpub2, hv5, hsupp5',
    by decide, by decide, hgr5⟩, hforged⟩

/-- Negative control 4 (Collision safety without assuming hash injectivity!):
Under a deliberately colliding `HashScheme Unit` where EVERY term and EVERY 64-hex
name map to the exact same digest `()`, trying to `publishLicensed` a proved theorem
`Empty ∈ UnivOf Empty` under the already-known manifest grant hash `univOfInHash`
(`∀ N:set, N ∈ UnivOf N`) is **REFUSED** because `checkConv` rejects the incompatible
propositions — proving logical soundness and grant protection never depend on hash
collision resistance. -/
def collidingScheme : HashScheme Unit where
  ops :=
    { hashInt32 := fun _ => ()
      hashPair := fun _ _ => ()
      hashTag := fun _ _ => ()
      typeRoot? := fun _ => some ()
      namedRoot? := fun name => if isContentHash name then some () else none }
  parseName := fun name => if isContentHash name then some () else none
  named_eq := rfl
  specialEx := none
  specialEq := none
  specialNeq := none

theorem colliding_hash_cannot_overwrite_manifest_grant :
    let cs3 : ContentStore Unit := ContentStore.ofStore s3
    contentId collidingScheme .egal [] 16 false emptyInUnivOfEmpty = .ok (some ()) ∧
    collidingScheme.parseName univOfInHash = some () ∧
    publishLicensed collidingScheme cs3 univOfInHash 1 2 = .error .refused := by
  have hnorm1 : MathdataKernel.normalize env0 16 univOfInProp = some univOfInNorm := by
    simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
      env0, envPreGrant, addKnown, addTerm, egalInitialEnv, egalPrimitives, univOfInProp,
      univOfInNorm, Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash,
      setTp, inTp, emptyTp, univOfTp]
  have hnorm2 : MathdataKernel.normalize env0 16 emptyInUnivOfEmpty = some emptyInUnivNorm := by
    simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
      env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
      Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]
  have hdiff : checkConv env0 16 univOfInProp emptyInUnivOfEmpty = .error .refused :=
    (checkConv_refused_iff _ _ _ _).mpr ⟨univOfInNorm, emptyInUnivNorm, by decide, hnorm1, hnorm2⟩
  have hcid : contentId collidingScheme .egal [] 16 false emptyInUnivOfEmpty = .ok (some ()) := by
    decide
  have hparse : collidingScheme.parseName univOfInHash = some () := by decide
  have hchk : checkProposition env0 0 [] emptyInUnivOfEmpty = true := by decide
  have hn : checkNorm env0 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm :=
    (checkNorm_ok_iff _ _ _ _).mpr hnorm2
  have hlk : env0.lookupKnown? univOfInHash = some univOfInProp := by decide
  have hlic : labelLicensed collidingScheme univOfInHash (some ()) = true := by decide
  refine ⟨hcid, hparse, ?_⟩
  have ht : s3.terms[1]? = some emptyInUnivOfEmpty := rfl
  have hp : s3.proofs[2]? = some row2 := rfl
  simp only [publishLicensed, ContentStore.ofStore, ht, hp, row2,
    show s3.env = env0 from rfl, show s3.fuel = 16 from rfl,
    show s3.authority.profile = .egal from rfl,
    hchk, and_self, ↓reduceIte, hn, hcid, hlic, hlk, hparse, hdiff]

/-- Negative control 5 (Fuel exhaustion vs refusal separation):
At `fuel = 0`, `defineLicensed` on reducible `redexEmpty` and `publishLicensed` on
reducible `redexEmptyInUniv` return `.error .incomplete`, strictly distinct from
`.error .refused`. -/
theorem licensed_ops_return_incomplete_on_fuel_exhaustion :
    let lowDef : Store := { s4 with fuel := 0, terms := #[.named emptyHash, emptyInUnivOfEmpty, redexEmpty] }
    let lowPub : Store := { s2 with fuel := 0, terms := #[.named emptyHash, redexEmptyInUniv] }
    defineLicensed symScheme (ContentStore.ofStore lowDef) "low_def" 2 = .error .incomplete ∧
    defineLicensed symScheme (ContentStore.ofStore lowDef) "low_def" 2 ≠ .error .refused ∧
    publishLicensed symScheme (ContentStore.ofStore lowPub) "low_pub" 1 2 = .error .incomplete ∧
    publishLicensed symScheme (ContentStore.ofStore lowPub) "low_pub" 1 2 ≠ .error .refused := by
  let lowDef : Store := { s4 with fuel := 0, terms := #[.named emptyHash, emptyInUnivOfEmpty, redexEmpty] }
  let lowPub : Store := { s2 with fuel := 0, terms := #[.named emptyHash, redexEmptyInUniv] }
  have hdef : defineLicensed symScheme (ContentStore.ofStore lowDef) "low_def" 2 =
      .error .incomplete := by
    decide
  have hpub : publishLicensed symScheme (ContentStore.ofStore lowPub) "low_pub" 1 2 =
      .error .incomplete := by
    have hchk : checkProposition env0 0 [] redexEmptyInUniv = true := by decide
    have hn0 : checkNorm env0 0 redexEmptyInUniv = .error .incomplete := by
      refine (checkNorm_incomplete_iff _ _ _).mpr ?_
      simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, redexEmptyInUniv, redexEmpty,
        env0, envPreGrant, addKnown, addTerm, Environment.lookupTerm?, lookupTermList?,
        inHash, emptyHash, univOfHash]
    have ht : lowPub.terms[1]? = some redexEmptyInUniv := rfl
    have hp : lowPub.proofs[2]? = some row2 := rfl
    simp only [publishLicensed, ContentStore.ofStore, ht, hp, row2,
      show lowPub.env = env0 from rfl, show lowPub.fuel = 0 from rfl,
      hchk, and_self, ↓reduceIte, hn0]
  refine ⟨hdef, ?_, hpub, ?_⟩
  · rw [hdef]; decide
  · rw [hpub]; decide

/-- Negative control 6: Authority refusals preserved — duplicate 64-hex `defineLicensed`
refused, duplicate local `publishLicensed` refused, open-context `publishLicensed`
refused, and wrong-claim `publishLicensed` refused. -/
theorem licensed_authority_refusals_preserved :
    -- Duplicate 64-hex DEFINE on already-defined `inHash`
    defineLicensed symScheme (ContentStore.ofStore { s0 with terms := #[.prim 1] }) inHash 0 =
      .error .refused ∧
    -- Duplicate local PUBLISH on already-published `"empty_in_its_universe"`
    publishLicensed symScheme (ContentStore.ofStore s4) "empty_in_its_universe" 1 2 =
      .error .refused ∧
    -- Open-context PUBLISH on `HYP` handle in `pureNDSetup`
    publishLicensed symScheme (ContentStore.ofStore { pureNDSetup with proofs := #[row0, ndRow1] })
      "bad_open" 0 1 = .error .refused ∧
    -- Wrong-claim PUBLISH (`Empty ∈ Empty` against proof of `Empty ∈ UnivOf Empty`)
    publishLicensed symScheme (ContentStore.ofStore { s2 with terms := #[.named emptyHash, emptyInEmpty] })
      "bad_claim" 1 2 = .error .refused := by
  have hdupDef : defineLicensed symScheme (ContentStore.ofStore { s0 with terms := #[.prim 1] })
      inHash 0 = .error .refused := by
    decide
  have hopen : publishLicensed symScheme
      (ContentStore.ofStore { pureNDSetup with proofs := #[row0, ndRow1] }) "bad_open" 0 1 =
      .error .refused := by
    decide
  have hdupPub : publishLicensed symScheme (ContentStore.ofStore s4) "empty_in_its_universe" 1 2 =
      .error .refused := by
    have hchk : checkProposition envPub 0 [] emptyInUnivOfEmpty = true := by decide
    have hn : checkNorm envPub 16 emptyInUnivOfEmpty = .ok emptyInUnivNorm := by
      refine (checkNorm_ok_iff _ _ _ _).mpr ?_
      simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
        envPub, env0, envPreGrant, addKnown, addTerm, emptyInUnivOfEmpty, emptyInUnivNorm,
        Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]
    have hcid : contentId symScheme .egal [] 16 false emptyInUnivOfEmpty =
        .ok (some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                                  (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))) := by
      decide
    have hlic : labelLicensed symScheme "empty_in_its_universe"
        (some (.tag 98 (.pair (.tag 98 (.pair (.tag 96 (.int32 1)) (.tag 96 (.int32 2))))
                              (.tag 98 (.pair (.tag 96 (.int32 6)) (.tag 96 (.int32 2))))))) = true := by
      decide
    have hlk : envPub.lookupKnown? "empty_in_its_universe" = some emptyInUnivOfEmpty := by decide
    have hparse : symScheme.parseName "empty_in_its_universe" = none := rfl
    have ht : s4.terms[1]? = some emptyInUnivOfEmpty := rfl
    have hp : s4.proofs[2]? = some row2 := rfl
    simp only [publishLicensed, ContentStore.ofStore, ht, hp, row2,
      show s4.env = envPub from rfl, show s4.fuel = 16 from rfl,
      show s4.authority.profile = .egal from rfl,
      hchk, and_self, ↓reduceIte, hn, hcid, hlic, hlk, hparse]
  have hwrong : publishLicensed symScheme
      (ContentStore.ofStore { s2 with terms := #[.named emptyHash, emptyInEmpty] })
      "bad_claim" 1 2 = .error .refused := by
    have hchk : checkProposition env0 0 [] emptyInEmpty = true := by decide
    have hn : checkNorm env0 16 emptyInEmpty =
        .ok (.app (.app (.prim 1) (.prim 2)) (.prim 2)) := by
      refine (checkNorm_ok_iff _ _ _ _).mpr ?_
      simp [MathdataKernel.normalize, MathdataKernel.deltaNormalize, Tm.normalize, Tm.normalizeOne,
        env0, envPreGrant, addKnown, addTerm, emptyInEmpty,
        Environment.lookupTerm?, lookupTermList?, inHash, emptyHash, univOfHash]
    have hne : Tm.app (.app (.prim 1) (.prim 2)) (.prim 2) ≠ emptyInUnivNorm := by decide
    simp only [publishLicensed, ContentStore.ofStore,
      show ({ s2 with terms := #[.named emptyHash, emptyInEmpty] } : Store).terms[1]? =
        some emptyInEmpty from rfl,
      show ({ s2 with terms := #[.named emptyHash, emptyInEmpty] } : Store).proofs[2]? =
        some row2 from rfl,
      row2, show s2.env = env0 from rfl, show s2.fuel = 16 from rfl,
      hchk, and_self, ↓reduceIte, hn, hne]
  exact ⟨hdupDef, hdupPub, hopen, hwrong⟩

end Mettapedia.Logic.TierZero.Adequacy.MegalodonNativeContentHash

end
