module

public import Mathlib.Data.Nat.Pairing
public import Mettapedia.Logic.TierZero.QDag.GSLTProofs
public import Mettapedia.Logic.TierZero.Certification.Criterion
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0ReadBack
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Streams
public import Mettapedia.Logic.TierZero.Certification.Systems.MM0Proofs
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.SmallTable
public import Mettapedia.Languages.MM0.Kernel.ProofComplexity
public import Mettapedia.Languages.MM0.Kernel.DefinitionFreeConversion
public import Mettapedia.Languages.MM0.Formats.MMB.HeapGrowth

/-!
# Faithful GSLT Q-DAG outsourcing to MM0 (`ProofWitness`, `.mmb` streams, and `MM0Proofs`)

This module formalizes an independent external trusted-computing-base bridge from
any validated GSLT calculus (`ValidatedCalculusLanguageDef`) and higher-order
binder-scoped recorded equality (`GSLTProofs.HypScopedEq`) to the Lean MM0 kernel
(`Languages.MM0.Kernel`, `Systems.MM0`), its proof-object read-back
(`Systems.MM0.readBack`), and its heap-sharing binary proof machine
(`Formats.MMB`, `Systems.MM0.streamChecker`, `Systems.MM0Proofs`).

## Main results

1. **Injective GSLT `Pattern` encoding and faithful zero-ambient-axiom MM0 scope.**
   Every `Pattern` (including `.bvar`, `.fvar`, `.apply`, `.lambda`,
   `.multiLambda`, `.subst`, and `.collection`) encodes injectively into closed,
   well-typed first-order MM0 `Preterm`s over a fixed 21-constructor MM0
   `TermSignature` (`encodePattern`, `decodePattern?`, `encodePattern_injective`,
   `encodePattern_hasType`), alongside canonical nameless/de Bruijn lowering
   (`lowerPattern`). Every grounded `RuleApplication` of `definition` maps
   canonically to an MM0 theorem entry in `gsltScope definition` with zero
   ambient axioms, giving exact provability reflection
   (`mm0_provable_iff_gslt_provable`), exact `DeBruijn.through` authority
   (`gslt_through_mm0_authority`), computable data-level read-back
   (`readBackGSLTMM0`, `readBackGSLTMM0_compileDerivation`), and direct
   `DeBruijn.ReadBack.through` transport on the conversion-free step signature
   (`readBack_through_gslt`).
2. **Higher-order binder-scoped recorded equality to MM0 with real conversions.**
   Over any binding signature with a discrete codec, `GSLTProofs.HypScopedEq`
   and `GSLTProofs.ScopedEqRule` compile into an MM0 environment with a genuine
   definition (`eqNamedApp := eqCoreApp`) so `.alpha` steps compile to real
   `ProofWitness.conversion` nodes using `ConvWitness.unfold`, `ConvWitness.symm`,
   `ConvWitness.trans`, and `ConvWitness.congruence` — extending strictly beyond
   definition-free/equation-free fragments, with soundness, completeness,
   node-for-node read-back, and explicit non-unit witness-size accounting.
3. **Shared Q-DAG (`Layout.Row`) to heap-shared MM0 binary streams (`Formats.MMB`).**
   Any accepted shared GSLT Q-DAG (`Layout.run`) compiles via topological memoized
   DAG emission into a heap-shared `.mmb` `List ProofCmd` accepted by
   `Systems.MM0.streamChecker` and `Systems.MM0Proofs.running`, preserving linear
   `O(m + P)` proof-step size with zero exponential blow-up. On
   `GSLTProofs.expCorpus`, a fixed 2-theorem schematic MMB table verifies
   `expClaim k` in `11 * k + 9` commands while every accepted tree-shaped
   `ProofWitness` has `Cost.proofSize ≥ 2 ^ (k + 1) - 1 ≥ 2 ^ k`.
4. **Explicitly proved structural mismatches and separating controls.**
   * Native α-invariance vs MM0 bound-variable-name sensitivity (`SmallTable`).
   * Q-DAG `TAKE` slot reclamation (constant peak width `1`) vs MM0's
     append-only heap (`heap.length ≥ k + 1` monotonically).
   * Local hypothesis references (`ProofWitness.hyp`) vs MM0 bound/regular
     variable and disjoint-variable (DV) discipline.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.MM0Export

open Mettapedia.Logic
open Mettapedia.Logic.TierZero.QDag
open Mettapedia.Logic.TierZero.QDag.GSLTProofs
open Mettapedia.Logic.TierZero.Certification
open Mettapedia.Logic.TierZero.Certification.Systems
open Mettapedia.TypeTheory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.KernelAuthority (Checker)
open Mettapedia.Languages.MM0
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.Formats.MMB

/-! ## Section 1: Injective GSLT `Pattern` encoding and faithful MM0 scope -/

section PatternEncoding

/-! ### Fixed 7-sort, 21-constructor MM0 signature for GSLT patterns -/

/-- Provable sort of encoded GSLT patterns. -/
abbrev patSort : Nat := 0
abbrev natSort : Nat := 1
abbrev strSort : Nat := 2
abbrev patListSort : Nat := 3
abbrev optStrSort : Nat := 4
abbrev strListSort : Nat := 5
abbrev collTypeSort : Nat := 6

/-- Fixed sort table shared by the MM0 kernel and MMB proof machine. -/
def gsltMMBSorts : List SortInfo :=
  [ { provable := true }
  , {}
  , {}
  , {}
  , {}
  , {}
  , {} ]

/-- Kernel sort signature corresponding to `gsltMMBSorts`. -/
def gsltSorts : SortSignature := fun s => gsltMMBSorts[s]?

abbrev symNat0 : Nat := 0
abbrev symNatOdd : Nat := 1
abbrev symNatEven : Nat := 2
abbrev symStrNil : Nat := 3
abbrev symStrCons : Nat := 4
abbrev symOptStrNone : Nat := 5
abbrev symOptStrSome : Nat := 6
abbrev symStrListNil : Nat := 7
abbrev symStrListCons : Nat := 8
abbrev symCollVec : Nat := 9
abbrev symCollHashBag : Nat := 10
abbrev symCollHashSet : Nat := 11
abbrev symPatNil : Nat := 12
abbrev symPatCons : Nat := 13
abbrev symPatBVar : Nat := 14
abbrev symPatFVar : Nat := 15
abbrev symPatApply : Nat := 16
abbrev symPatLambda : Nat := 17
abbrev symPatMultiLambda : Nat := 18
abbrev symPatSubst : Nat := 19
abbrev symPatCollection : Nat := 20

/-- First-order specification `(argSorts, resultSort)` for each of the 21 constructors. -/
def gsltTermSpecs : List (List Nat × Nat) :=
  [ ([], natSort)                                     -- 0: nat0
  , ([natSort], natSort)                              -- 1: natOdd
  , ([natSort], natSort)                              -- 2: natEven
  , ([], strSort)                                     -- 3: strNil
  , ([natSort, strSort], strSort)                     -- 4: strCons
  , ([], optStrSort)                                  -- 5: optStrNone
  , ([strSort], optStrSort)                           -- 6: optStrSome
  , ([], strListSort)                                 -- 7: strListNil
  , ([strSort, strListSort], strListSort)             -- 8: strListCons
  , ([], collTypeSort)                                -- 9: collVec
  , ([], collTypeSort)                                -- 10: collHashBag
  , ([], collTypeSort)                                -- 11: collHashSet
  , ([], patListSort)                                 -- 12: patNil
  , ([patSort, patListSort], patListSort)             -- 13: patCons
  , ([natSort], patSort)                              -- 14: patBVar
  , ([strSort], patSort)                              -- 15: patFVar
  , ([strSort, patListSort], patSort)                 -- 16: patApply
  , ([optStrSort, patSort], patSort)                  -- 17: patLambda
  , ([natSort, strListSort, patSort], patSort)        -- 18: patMultiLambda
  , ([patSort, patSort], patSort)                     -- 19: patSubst
  , ([collTypeSort, patListSort, optStrSort], patSort) -- 20: patCollection
  ]

/-- Build a closed regular MM0 `TermDecl` from argument sorts and result sort. -/
def mkRegularTermDecl (argSorts : List Nat) (res : Nat) : TermDecl :=
  ⟨argSorts.map fun s => .regular s ∅, res, ∅⟩

/-- Build a closed regular MMB `TermEntry` from argument sorts and result sort. -/
def mkRegularTermEntry (argSorts : List Nat) (res : Nat) : TermEntry :=
  ⟨res, argSorts.map fun s => ⟨s, false, ∅⟩, ⟨res, false, ∅⟩, none⟩

/-- Fixed 21-constructor MM0 `TermSignature` for GSLT patterns. -/
def gsltTermSignature : TermSignature := fun idx =>
  (gsltTermSpecs[idx]?).map fun spec => mkRegularTermDecl spec.1 spec.2

/-- Fixed 21-constructor MMB term table matching `gsltTermSignature`. -/
def gsltMMBTerms : List TermEntry :=
  gsltTermSpecs.map fun spec => mkRegularTermEntry spec.1 spec.2

/-! ### Bijective base-2 encoding of `Nat`, `String`, and `Pattern` into MM0 `Preterm` -/

/-- Bijective base-2 encoding of `Nat` into MM0 `Preterm` (`0 ↦ nat0`, `2k+1 ↦ natOdd k`,
`2k+2 ↦ natEven k`). Depth is `O(log n)`. -/
def encodeNat : Nat → Preterm
  | 0 => .term symNat0
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        .app (.term symNatOdd) (encodeNat (n / 2))
      else
        .app (.term symNatEven) (encodeNat ((n - 1) / 2))
termination_by n => n

/-- Computable left inverse of `encodeNat`. -/
def decodeNat? : Preterm → Option Nat
  | .term 0 => some 0
  | .app (.term 1) x => (decodeNat? x).map fun k => 2 * k + 1
  | .app (.term 2) x => (decodeNat? x).map fun k => 2 * k + 2
  | _ => none

theorem decodeNat?_encodeNat (n : Nat) : decodeNat? (encodeNat n) = some n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rw [encodeNat]; rfl
      | succ m =>
          rw [encodeNat]
          by_cases hodd : (m + 1) % 2 = 1
          · simp only [hodd, ↓reduceIte, decodeNat?]
            rw [ih (m / 2) (by omega)]
            simp only [Option.map_some, Option.some.injEq]
            omega
          · simp only [hodd, ↓reduceIte, decodeNat?]
            rw [ih ((m - 1) / 2) (by omega)]
            simp only [Option.map_some, Option.some.injEq]
            omega

theorem encodeNat_hasType (ctx : Context) (n : Nat) :
    Preterm.HasType gsltTermSignature ctx (encodeNat n) [] natSort := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [encodeNat]
          exact .term (show gsltTermSignature symNat0 = some (mkRegularTermDecl [] natSort) from rfl)
      | succ m =>
          rw [encodeNat]
          by_cases hodd : (m + 1) % 2 = 1
          · simp only [hodd, ↓reduceIte]
            exact .regular
              (.term (show gsltTermSignature symNatOdd = some (mkRegularTermDecl [natSort] natSort) from rfl))
              (ih (m / 2) (by omega))
          · simp only [hodd, ↓reduceIte]
            exact .regular
              (.term (show gsltTermSignature symNatEven = some (mkRegularTermDecl [natSort] natSort) from rfl))
              (ih ((m - 1) / 2) (by omega))

def encodeCharList : List Char → Preterm
  | [] => .term symStrNil
  | c :: cs => Preterm.applyArgs (.term symStrCons) [encodeNat c.toNat, encodeCharList cs]

def decodeCharList? : Preterm → Option (List Char)
  | .term 3 => some []
  | .app (.app (.term 4) hd) tl => do
      let n ← decodeNat? hd
      let cs ← decodeCharList? tl
      pure (Char.ofNat n :: cs)
  | _ => none

theorem decodeCharList?_encodeCharList (cs : List Char) :
    decodeCharList? (encodeCharList cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp [encodeCharList, Preterm.applyArgs, decodeCharList?, decodeNat?_encodeNat, ih,
        Char.ofNat_toNat]

theorem encodeCharList_hasType (ctx : Context) (cs : List Char) :
    Preterm.HasType gsltTermSignature ctx (encodeCharList cs) [] strSort := by
  induction cs with
  | nil =>
      exact .term (show gsltTermSignature symStrNil = some (mkRegularTermDecl [] strSort) from rfl)
  | cons c cs ih =>
      exact .regular
        (.regular
          (.term (show gsltTermSignature symStrCons =
            some (mkRegularTermDecl [natSort, strSort] strSort) from rfl))
          (encodeNat_hasType ctx c.toNat))
        ih

def encodeString (s : String) : Preterm := encodeCharList s.toList

def decodeString? (e : Preterm) : Option String :=
  (decodeCharList? e).map String.ofList

theorem decodeString?_encodeString (s : String) : decodeString? (encodeString s) = some s := by
  simp [decodeString?, encodeString, decodeCharList?_encodeCharList]

theorem encodeString_hasType (ctx : Context) (s : String) :
    Preterm.HasType gsltTermSignature ctx (encodeString s) [] strSort :=
  encodeCharList_hasType ctx s.toList

def encodeOptString : Option String → Preterm
  | none => .term symOptStrNone
  | some s => .app (.term symOptStrSome) (encodeString s)

def decodeOptString? : Preterm → Option (Option String)
  | .term 5 => some none
  | .app (.term 6) e => (decodeString? e).map some
  | _ => none

theorem decodeOptString?_encodeOptString (o : Option String) :
    decodeOptString? (encodeOptString o) = some o := by
  cases o with
  | none => rfl
  | some s => simp [encodeOptString, decodeOptString?, decodeString?_encodeString]

theorem encodeOptString_hasType (ctx : Context) (o : Option String) :
    Preterm.HasType gsltTermSignature ctx (encodeOptString o) [] optStrSort := by
  cases o with
  | none =>
      exact .term (show gsltTermSignature symOptStrNone = some (mkRegularTermDecl [] optStrSort) from rfl)
  | some s =>
      exact .regular
        (.term (show gsltTermSignature symOptStrSome = some (mkRegularTermDecl [strSort] optStrSort) from rfl))
        (encodeString_hasType ctx s)

def encodeStringList : List String → Preterm
  | [] => .term symStrListNil
  | s :: ss => Preterm.applyArgs (.term symStrListCons) [encodeString s, encodeStringList ss]

def decodeStringList? : Preterm → Option (List String)
  | .term 7 => some []
  | .app (.app (.term 8) hd) tl => do
      let s ← decodeString? hd
      let ss ← decodeStringList? tl
      pure (s :: ss)
  | _ => none

theorem decodeStringList?_encodeStringList (ss : List String) :
    decodeStringList? (encodeStringList ss) = some ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      simp [encodeStringList, Preterm.applyArgs, decodeStringList?, decodeString?_encodeString, ih]

theorem encodeStringList_hasType (ctx : Context) (ss : List String) :
    Preterm.HasType gsltTermSignature ctx (encodeStringList ss) [] strListSort := by
  induction ss with
  | nil =>
      exact .term (show gsltTermSignature symStrListNil = some (mkRegularTermDecl [] strListSort) from rfl)
  | cons s ss ih =>
      exact .regular
        (.regular
          (.term (show gsltTermSignature symStrListCons =
            some (mkRegularTermDecl [strSort, strListSort] strListSort) from rfl))
          (encodeString_hasType ctx s))
        ih

def encodeCollType : CollType → Preterm
  | .vec => .term symCollVec
  | .hashBag => .term symCollHashBag
  | .hashSet => .term symCollHashSet

def decodeCollType? : Preterm → Option CollType
  | .term 9 => some .vec
  | .term 10 => some .hashBag
  | .term 11 => some .hashSet
  | _ => none

theorem decodeCollType?_encodeCollType (ct : CollType) :
    decodeCollType? (encodeCollType ct) = some ct := by
  cases ct <;> rfl

theorem encodeCollType_hasType (ctx : Context) (ct : CollType) :
    Preterm.HasType gsltTermSignature ctx (encodeCollType ct) [] collTypeSort := by
  cases ct with
  | vec => exact .term (show gsltTermSignature symCollVec = some (mkRegularTermDecl [] collTypeSort) from rfl)
  | hashBag => exact .term (show gsltTermSignature symCollHashBag = some (mkRegularTermDecl [] collTypeSort) from rfl)
  | hashSet => exact .term (show gsltTermSignature symCollHashSet = some (mkRegularTermDecl [] collTypeSort) from rfl)

mutual

/-- Full-fidelity injective encoding of any GSLT `Pattern` (including `.bvar`, `.fvar`,
`.apply`, `.lambda`, `.multiLambda`, `.subst`, and `.collection`) as a closed,
well-typed first-order MM0 `Preterm`. -/
def encodePattern : Pattern → Preterm
  | .bvar n => .app (.term symPatBVar) (encodeNat n)
  | .fvar x => .app (.term symPatFVar) (encodeString x)
  | .apply c args => Preterm.applyArgs (.term symPatApply) [encodeString c, encodePatternList args]
  | .lambda nm body => Preterm.applyArgs (.term symPatLambda) [encodeOptString nm, encodePattern body]
  | .multiLambda k nms body =>
      Preterm.applyArgs (.term symPatMultiLambda) [encodeNat k, encodeStringList nms, encodePattern body]
  | .subst body repl =>
      Preterm.applyArgs (.term symPatSubst) [encodePattern body, encodePattern repl]
  | .collection ct elems rest =>
      Preterm.applyArgs (.term symPatCollection)
        [encodeCollType ct, encodePatternList elems, encodeOptString rest]

def encodePatternList : List Pattern → Preterm
  | [] => .term symPatNil
  | p :: ps => Preterm.applyArgs (.term symPatCons) [encodePattern p, encodePatternList ps]

end

mutual

/-- Computable left inverse of `encodePattern`. -/
def decodePattern? : Preterm → Option Pattern
  | .app (.term 14) n => (decodeNat? n).map Pattern.bvar
  | .app (.term 15) x => (decodeString? x).map Pattern.fvar
  | .app (.app (.term 16) c) args => do
      let c' ← decodeString? c
      let args' ← decodePatternList? args
      pure (.apply c' args')
  | .app (.app (.term 17) nm) body => do
      let nm' ← decodeOptString? nm
      let body' ← decodePattern? body
      pure (.lambda nm' body')
  | .app (.app (.app (.term 18) k) nms) body => do
      let k' ← decodeNat? k
      let nms' ← decodeStringList? nms
      let body' ← decodePattern? body
      pure (.multiLambda k' nms' body')
  | .app (.app (.term 19) body) repl => do
      let body' ← decodePattern? body
      let repl' ← decodePattern? repl
      pure (.subst body' repl')
  | .app (.app (.app (.term 20) ct) elems) rest => do
      let ct' ← decodeCollType? ct
      let elems' ← decodePatternList? elems
      let rest' ← decodeOptString? rest
      pure (.collection ct' elems' rest')
  | _ => none

def decodePatternList? : Preterm → Option (List Pattern)
  | .term 12 => some []
  | .app (.app (.term 13) hd) tl => do
      let p ← decodePattern? hd
      let ps ← decodePatternList? tl
      pure (p :: ps)
  | _ => none

end

mutual

theorem decodePattern?_encodePattern : ∀ p : Pattern, decodePattern? (encodePattern p) = some p
  | .bvar n => by simp [encodePattern, decodePattern?, decodeNat?_encodeNat]
  | .fvar x => by simp [encodePattern, decodePattern?, decodeString?_encodeString]
  | .apply c args => by
      simp [encodePattern, Preterm.applyArgs, decodePattern?, decodeString?_encodeString,
        decodePatternList?_encodePatternList args]
  | .lambda nm body => by
      simp [encodePattern, Preterm.applyArgs, decodePattern?, decodeOptString?_encodeOptString,
        decodePattern?_encodePattern body]
  | .multiLambda k nms body => by
      simp [encodePattern, Preterm.applyArgs, decodePattern?, decodeNat?_encodeNat,
        decodeStringList?_encodeStringList, decodePattern?_encodePattern body]
  | .subst body repl => by
      simp [encodePattern, Preterm.applyArgs, decodePattern?,
        decodePattern?_encodePattern body, decodePattern?_encodePattern repl]
  | .collection ct elems rest => by
      simp [encodePattern, Preterm.applyArgs, decodePattern?, decodeCollType?_encodeCollType,
        decodePatternList?_encodePatternList elems, decodeOptString?_encodeOptString]

theorem decodePatternList?_encodePatternList :
    ∀ ps : List Pattern, decodePatternList? (encodePatternList ps) = some ps
  | [] => rfl
  | p :: ps => by
      simp [encodePatternList, Preterm.applyArgs, decodePatternList?,
        decodePattern?_encodePattern p, decodePatternList?_encodePatternList ps]

end

/-- `encodePattern` is injective on all GSLT `Pattern`s (including binders and collections). -/
theorem encodePattern_injective : Function.Injective encodePattern := by
  intro p₁ p₂ h
  have hd := congrArg decodePattern? h
  rw [decodePattern?_encodePattern, decodePattern?_encodePattern] at hd
  exact Option.some.inj hd

theorem encodePattern_list_injective {ps₁ ps₂ : List Pattern}
    (h : ps₁.map encodePattern = ps₂.map encodePattern) : ps₁ = ps₂ :=
  List.map_injective_iff.mpr encodePattern_injective h

mutual

/-- Every encoded GSLT `Pattern` is well-typed of provable sort `patSort` in any context. -/
theorem encodePattern_hasType (ctx : Context) :
    ∀ p : Pattern, Preterm.HasType gsltTermSignature ctx (encodePattern p) [] patSort
  | .bvar n =>
      .regular (.term (show gsltTermSignature symPatBVar =
        some (mkRegularTermDecl [natSort] patSort) from rfl))
        (encodeNat_hasType ctx n)
  | .fvar x =>
      .regular (.term (show gsltTermSignature symPatFVar =
        some (mkRegularTermDecl [strSort] patSort) from rfl))
        (encodeString_hasType ctx x)
  | .apply c args =>
      .regular
        (.regular (.term (show gsltTermSignature symPatApply =
          some (mkRegularTermDecl [strSort, patListSort] patSort) from rfl))
          (encodeString_hasType ctx c))
        (encodePatternList_hasType ctx args)
  | .lambda nm body =>
      .regular
        (.regular (.term (show gsltTermSignature symPatLambda =
          some (mkRegularTermDecl [optStrSort, patSort] patSort) from rfl))
          (encodeOptString_hasType ctx nm))
        (encodePattern_hasType ctx body)
  | .multiLambda k nms body =>
      .regular
        (.regular
          (.regular (.term (show gsltTermSignature symPatMultiLambda =
            some (mkRegularTermDecl [natSort, strListSort, patSort] patSort) from rfl))
            (encodeNat_hasType ctx k))
          (encodeStringList_hasType ctx nms))
        (encodePattern_hasType ctx body)
  | .subst body repl =>
      .regular
        (.regular (.term (show gsltTermSignature symPatSubst =
          some (mkRegularTermDecl [patSort, patSort] patSort) from rfl))
          (encodePattern_hasType ctx body))
        (encodePattern_hasType ctx repl)
  | .collection ct elems rest =>
      .regular
        (.regular
          (.regular (.term (show gsltTermSignature symPatCollection =
            some (mkRegularTermDecl [collTypeSort, patListSort, optStrSort] patSort) from rfl))
            (encodeCollType_hasType ctx ct))
          (encodePatternList_hasType ctx elems))
        (encodeOptString_hasType ctx rest)

theorem encodePatternList_hasType (ctx : Context) :
    ∀ ps : List Pattern, Preterm.HasType gsltTermSignature ctx (encodePatternList ps) [] patListSort
  | [] =>
      .term (show gsltTermSignature symPatNil = some (mkRegularTermDecl [] patListSort) from rfl)
  | p :: ps =>
      .regular
        (.regular (.term (show gsltTermSignature symPatCons =
          some (mkRegularTermDecl [patSort, patListSort] patListSort) from rfl))
          (encodePattern_hasType ctx p))
        (encodePatternList_hasType ctx ps)

end

/-- Every encoded GSLT pattern is a closed MM0 statement (`Preterm.IsStatement`). -/
theorem encodePattern_isStatement (ctx : Context) (p : Pattern) :
    Preterm.IsStatement gsltSorts gsltTermSignature ctx (encodePattern p) :=
  ⟨patSort, { provable := true }, encodePattern_hasType ctx p, rfl, rfl⟩

/-- Every encoded GSLT pattern is closed (`VarsBelow 0`), hence invariant under any substitution. -/
theorem encodePattern_substitutes (σ : Substitution) (p : Pattern) :
    Preterm.Substitutes σ (encodePattern p) (encodePattern p) := by
  have hv : Preterm.VarsBelow 0 (encodePattern p) := (encodePattern_hasType [] p).varsBelow
  have hsub : (encodePattern p).substitute σ = some (encodePattern p) := by
    rw [Preterm.substitute_congr σ Substitution.identity (encodePattern p) (fun idx hoc =>
      absurd (hv.occurs_lt hoc) (Nat.not_lt_zero idx))]
    exact Preterm.substitute_identity _
  exact Preterm.substitute_sound hsub

/-! ### Explicit nameless/de Bruijn lowering of higher-order `.lambda`/`.multiLambda`/`.subst` -/

mutual

/-- Strip surface binder display names while keeping every de Bruijn `.bvar`, `.lambda`,
`.multiLambda`, and `.subst` structure intact. -/
def canonicalizePattern : Pattern → Pattern
  | .bvar n => .bvar n
  | .fvar x => .fvar x
  | .apply c args => .apply c (canonicalizePatternList args)
  | .lambda _ body => .lambda none (canonicalizePattern body)
  | .multiLambda k _ body => .multiLambda k [] (canonicalizePattern body)
  | .subst body repl => .subst (canonicalizePattern body) (canonicalizePattern repl)
  | .collection ct elems rest => .collection ct (canonicalizePatternList elems) rest

def canonicalizePatternList : List Pattern → List Pattern
  | [] => []
  | p :: ps => canonicalizePattern p :: canonicalizePatternList ps

end

/-- Explicit nameless/de Bruijn lowering of higher-order GSLT patterns into first-order MM0. -/
def lowerPattern (p : Pattern) : Preterm :=
  encodePattern (canonicalizePattern p)

mutual

theorem canonicalizePattern_eq_of_canonical :
    ∀ p : Pattern, p.hasCanonicalBinderMetadata = true → canonicalizePattern p = p
  | .bvar _, _ => rfl
  | .fvar _, _ => rfl
  | .apply c args, h => by
      simp only [canonicalizePattern, Pattern.hasCanonicalBinderMetadata] at h ⊢
      exact congrArg (Pattern.apply c) (canonicalizePatternList_eq_of_canonical args h)
  | .lambda nm body, h => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at h
      cases nm with
      | none =>
          simp only [canonicalizePattern]
          exact congrArg (Pattern.lambda none) (canonicalizePattern_eq_of_canonical body h.2)
      | some _ => simp at h
  | .multiLambda k nms body, h => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at h
      cases nms with
      | nil =>
          simp only [canonicalizePattern]
          exact congrArg (Pattern.multiLambda k []) (canonicalizePattern_eq_of_canonical body h.2)
      | cons _ _ => simp at h
  | .subst body repl, h => by
      simp only [Pattern.hasCanonicalBinderMetadata, Bool.and_eq_true] at h
      simp only [canonicalizePattern]
      exact congrArg₂ Pattern.subst
        (canonicalizePattern_eq_of_canonical body h.1)
        (canonicalizePattern_eq_of_canonical repl h.2)
  | .collection ct elems rest, h => by
      simp only [Pattern.hasCanonicalBinderMetadata] at h
      simp only [canonicalizePattern]
      exact congrArg (fun es => Pattern.collection ct es rest)
        (canonicalizePatternList_eq_of_canonical elems h)

theorem canonicalizePatternList_eq_of_canonical :
    ∀ ps : List Pattern, Pattern.hasCanonicalBinderMetadataList ps = true →
      canonicalizePatternList ps = ps
  | [], _ => rfl
  | p :: ps, h => by
      simp only [Pattern.hasCanonicalBinderMetadataList, Bool.and_eq_true] at h
      simp only [canonicalizePatternList,
        canonicalizePattern_eq_of_canonical p h.1,
        canonicalizePatternList_eq_of_canonical ps h.2]

end

/-- On every provable GSLT pattern, nameless lowering agrees identically with `encodePattern`. -/
theorem lowerPattern_eq_encodePattern_of_provable (definition : ValidatedCalculusLanguageDef)
    {pat : Pattern} (h : (GSLTCalculus.signature definition).Provable pat) :
    lowerPattern pat = encodePattern pat := by
  unfold lowerPattern
  rw [canonicalizePattern_eq_of_canonical pat (GSLTCalculus.groundJudgment_of_provable definition h).2.2]

/-! ### Canonical `Nat` coding of `RuleInstance` for zero-ambient-axiom MM0 theorem tables -/

def encListNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (encListNat xs) + 1

def decListNat : Nat → List Nat
  | 0 => []
  | n + 1 =>
      have : (Nat.unpair n).2 < n + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le n)
      (Nat.unpair n).1 :: decListNat (Nat.unpair n).2
termination_by n => n

theorem decListNat_encListNat (xs : List Nat) : decListNat (encListNat xs) = xs := by
  induction xs with
  | nil => simp [encListNat, decListNat]
  | cons x xs ih =>
      simp [encListNat, decListNat, Nat.unpair_pair, ih]

def encStringNat (s : String) : Nat := encListNat (s.toList.map Char.toNat)

def decStringNat (n : Nat) : String := String.ofList ((decListNat n).map Char.ofNat)

theorem decStringNat_encStringNat (s : String) : decStringNat (encStringNat s) = s := by
  simp [decStringNat, encStringNat, decListNat_encListNat, List.map_map, Function.comp_def,
    Char.ofNat_toNat]

def encOptStringNat : Option String → Nat
  | none => 0
  | some s => encStringNat s + 1

def decOptStringNat : Nat → Option String
  | 0 => none
  | n + 1 => some (decStringNat n)

theorem decOptStringNat_encOptStringNat (o : Option String) :
    decOptStringNat (encOptStringNat o) = o := by
  cases o with
  | none => rfl
  | some s => simp [encOptStringNat, decOptStringNat, decStringNat_encStringNat]

def encStringListNat (ss : List String) : Nat := encListNat (ss.map encStringNat)

def decStringListNat (n : Nat) : List String := (decListNat n).map decStringNat

theorem decStringListNat_encStringListNat (ss : List String) :
    decStringListNat (encStringListNat ss) = ss := by
  simp [decStringListNat, encStringListNat, decListNat_encListNat, List.map_map, Function.comp_def,
    decStringNat_encStringNat]

def encCollTypeNat : CollType → Nat
  | .vec => 0
  | .hashBag => 1
  | .hashSet => 2

def decCollTypeNat? : Nat → Option CollType
  | 0 => some .vec
  | 1 => some .hashBag
  | 2 => some .hashSet
  | _ => none

theorem decCollTypeNat?_encCollTypeNat (ct : CollType) :
    decCollTypeNat? (encCollTypeNat ct) = some ct := by
  cases ct <;> rfl

mutual

def encPatternNat : Pattern → Nat
  | .bvar k => Nat.pair 0 k + 1
  | .fvar s => Nat.pair 1 (encStringNat s) + 1
  | .apply c args => Nat.pair 2 (Nat.pair (encStringNat c) (encPatternListNat args)) + 1
  | .lambda nm body => Nat.pair 3 (Nat.pair (encOptStringNat nm) (encPatternNat body)) + 1
  | .multiLambda k nms body =>
      Nat.pair 4 (Nat.pair k (Nat.pair (encStringListNat nms) (encPatternNat body))) + 1
  | .subst body repl => Nat.pair 5 (Nat.pair (encPatternNat body) (encPatternNat repl)) + 1
  | .collection ct elems rest =>
      Nat.pair 6 (Nat.pair (encCollTypeNat ct)
        (Nat.pair (encPatternListNat elems) (encOptStringNat rest))) + 1

def encPatternListNat : List Pattern → Nat
  | [] => 0
  | p :: ps => Nat.pair (encPatternNat p) (encPatternListNat ps) + 1

end

mutual

def decPatternNat : Nat → Option Pattern
  | 0 => none
  | n + 1 =>
      match (Nat.unpair n).1 with
      | 0 => some (.bvar (Nat.unpair n).2)
      | 1 => some (.fvar (decStringNat (Nat.unpair n).2))
      | 2 =>
          (decPatternListNat (Nat.unpair (Nat.unpair n).2).2).map
            (.apply (decStringNat (Nat.unpair (Nat.unpair n).2).1))
      | 3 =>
          (decPatternNat (Nat.unpair (Nat.unpair n).2).2).map
            (.lambda (decOptStringNat (Nat.unpair (Nat.unpair n).2).1))
      | 4 =>
          (decPatternNat (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2).map
            (.multiLambda (Nat.unpair (Nat.unpair n).2).1
              (decStringListNat (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1))
      | 5 => do
          let b ← decPatternNat (Nat.unpair (Nat.unpair n).2).1
          let r ← decPatternNat (Nat.unpair (Nat.unpair n).2).2
          pure (.subst b r)
      | 6 => do
          let ct' ← decCollTypeNat? (Nat.unpair (Nat.unpair n).2).1
          let es ← decPatternListNat (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1
          pure (.collection ct' es
            (decOptStringNat (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2))
      | _ => none
termination_by n => n
decreasing_by
  all_goals
    first
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _)
        (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)))
    | exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le _)
        (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)))

def decPatternListNat : Nat → Option (List Pattern)
  | 0 => some []
  | n + 1 => do
      let p ← decPatternNat (Nat.unpair n).1
      let ps ← decPatternListNat (Nat.unpair n).2
      pure (p :: ps)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le n)
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

end

mutual

theorem decPatternNat_encPatternNat : ∀ p : Pattern, decPatternNat (encPatternNat p) = some p
  | .bvar k => by rw [encPatternNat, decPatternNat]; simp [Nat.unpair_pair]
  | .fvar s => by rw [encPatternNat, decPatternNat]; simp [Nat.unpair_pair, decStringNat_encStringNat]
  | .apply c args => by
      rw [encPatternNat, decPatternNat]
      simp [Nat.unpair_pair, decStringNat_encStringNat, decPatternListNat_encPatternListNat args]
  | .lambda nm body => by
      rw [encPatternNat, decPatternNat]
      simp [Nat.unpair_pair, decOptStringNat_encOptStringNat, decPatternNat_encPatternNat body]
  | .multiLambda k nms body => by
      rw [encPatternNat, decPatternNat]
      simp [Nat.unpair_pair, decStringListNat_encStringListNat, decPatternNat_encPatternNat body]
  | .subst body repl => by
      rw [encPatternNat, decPatternNat]
      simp [Nat.unpair_pair, decPatternNat_encPatternNat body, decPatternNat_encPatternNat repl]
  | .collection ct elems rest => by
      rw [encPatternNat, decPatternNat]
      simp [Nat.unpair_pair, decCollTypeNat?_encCollTypeNat,
        decPatternListNat_encPatternListNat elems, decOptStringNat_encOptStringNat]

theorem decPatternListNat_encPatternListNat :
    ∀ ps : List Pattern, decPatternListNat (encPatternListNat ps) = some ps
  | [] => by rw [encPatternListNat, decPatternListNat]
  | p :: ps => by
      rw [encPatternListNat, decPatternListNat]
      simp [Nat.unpair_pair, decPatternNat_encPatternNat p, decPatternListNat_encPatternListNat ps]

end

def encRuleInstanceNat (ri : RuleInstance) : Nat :=
  Nat.pair (encStringNat ri.ruleId.value) (encPatternListNat ri.arguments)

def decRuleInstanceNat (n : Nat) : Option RuleInstance :=
  let idCode := (Nat.unpair n).1
  let argsCode := (Nat.unpair n).2
  (decPatternListNat argsCode).map fun args => ⟨⟨decStringNat idCode⟩, args⟩

/-- Canonical decoder accepting only the exact canonical `Nat` code of each `RuleInstance`,
establishing a strict bijection between `RuleInstance` and its canonical index domain. -/
def decRuleInstanceNatCanonical (n : Nat) : Option RuleInstance :=
  (decRuleInstanceNat n).bind fun ri =>
    if encRuleInstanceNat ri = n then some ri else none

theorem decRuleInstanceNat_encRuleInstanceNat (ri : RuleInstance) :
    decRuleInstanceNat (encRuleInstanceNat ri) = some ri := by
  rcases ri with ⟨⟨name⟩, args⟩
  simp [encRuleInstanceNat, decRuleInstanceNat, Nat.unpair_pair, decStringNat_encStringNat,
    decPatternListNat_encPatternListNat]

theorem decRuleInstanceNatCanonical_enc (ri : RuleInstance) :
    decRuleInstanceNatCanonical (encRuleInstanceNat ri) = some ri := by
  simp [decRuleInstanceNatCanonical, decRuleInstanceNat_encRuleInstanceNat]

theorem enc_of_decRuleInstanceNatCanonical {n : Nat} {ri : RuleInstance}
    (h : decRuleInstanceNatCanonical n = some ri) :
    encRuleInstanceNat ri = n := by
  unfold decRuleInstanceNatCanonical at h
  cases hd : decRuleInstanceNat n with
  | none => simp [hd] at h
  | some ri' =>
      simp only [hd, Option.bind_some] at h
      split at h
      · rename_i heq
        obtain rfl := Option.some.inj h
        exact heq
      · cases h

theorem encRuleInstanceNat_injective : Function.Injective encRuleInstanceNat := by
  intro a b h
  have hd := congrArg decRuleInstanceNat h
  rw [decRuleInstanceNat_encRuleInstanceNat, decRuleInstanceNat_encRuleInstanceNat] at hd
  exact Option.some.inj hd

/-! ### Zero-ambient-axiom MM0 environment for any `ValidatedCalculusLanguageDef` -/

/-- Exact MM0 theorem table for any validated GSLT calculus: index `idx` holds a closed
MM0 theorem entry iff `idx` canonically decodes to a `RuleInstance` whose `instantiateRule?`
succeeds in `definition`. Zero ambient axioms are added. -/
def gsltTheorems (definition : ValidatedCalculusLanguageDef) : TheoremSignature := fun idx =>
  (decRuleInstanceNatCanonical idx).bind fun ri =>
    (instantiateRule? definition ri).map fun pair =>
      ⟨[], pair.1.map encodePattern, encodePattern pair.2⟩

/-- Definition-free MM0 definition table for the base GSLT calculus export. -/
def gsltDefinitions : Definition.Signature := fun _ => none

/-- Faithful MM0 proof scope for any validated GSLT calculus (`context = []`, `hypotheses = []`,
zero ambient axioms, zero ambient definitions). -/
def gsltScope (definition : ValidatedCalculusLanguageDef) : BorrowedProofCursor.Scope where
  signature := gsltTermSignature
  definitions := gsltDefinitions
  theorems := gsltTheorems definition
  context := []
  hypotheses := []

theorem gsltTheorems_enc (definition : ValidatedCalculusLanguageDef) (ri : RuleInstance) :
    gsltTheorems definition (encRuleInstanceNat ri) =
      (instantiateRule? definition ri).map fun pair =>
        ⟨[], pair.1.map encodePattern, encodePattern pair.2⟩ := by
  simp [gsltTheorems, decRuleInstanceNatCanonical_enc]

theorem gsltTheorems_of_application {definition : ValidatedCalculusLanguageDef}
    {ri : RuleInstance} {premises : List Pattern} {concl : Pattern}
    (app : RuleApplication definition ri premises concl) :
    gsltTheorems definition (encRuleInstanceNat ri) =
      some ⟨[], premises.map encodePattern, encodePattern concl⟩ := by
  rw [gsltTheorems_enc, instantiateRule?_eq_some_iff_application.mpr app]
  rfl

theorem gsltTheorems_inv {definition : ValidatedCalculusLanguageDef}
    {idx : Nat} {decl : TheoremDecl}
    (h : gsltTheorems definition idx = some decl) :
    ∃ ri premises concl,
      idx = encRuleInstanceNat ri ∧
      RuleApplication definition ri premises concl ∧
      decl = ⟨[], premises.map encodePattern, encodePattern concl⟩ := by
  unfold gsltTheorems at h
  cases hd : decRuleInstanceNatCanonical idx with
  | none => simp [hd] at h
  | some ri =>
      simp only [hd, Option.bind_some] at h
      cases hi : instantiateRule? definition ri with
      | none => simp [hi] at h
      | some pair =>
          rcases pair with ⟨premises, concl⟩
          simp only [hi, Option.map_some, Option.some.injEq] at h
          exact ⟨ri, premises, concl, (enc_of_decRuleInstanceNatCanonical hd).symm,
            instantiateRule?_eq_some_iff_application.mp hi, h.symm⟩

/-- Every closed GSLT theorem declaration instantiates uniquely with `arguments = []`. -/
theorem gsltDecl_instantiates (premises : List Pattern) (concl : Pattern) :
    TheoremDecl.Instantiates gsltTermSignature []
      ⟨[], premises.map encodePattern, encodePattern concl⟩ []
      ⟨premises.map encodePattern, encodePattern concl⟩ where
  admissible := ⟨.nil, fun _ h => by cases h⟩
  hypotheses := by
    induction premises with
    | nil => exact .nil
    | cons p ps ih => exact .cons (encodePattern_substitutes _ p) ih
  conclusion := encodePattern_substitutes _ concl

theorem gsltDecl_instantiates_inv {premises : List Pattern} {concl : Pattern}
    {args : List Preterm} {inst : TheoremInstance}
    (h : TheoremDecl.Instantiates gsltTermSignature []
      ⟨[], premises.map encodePattern, encodePattern concl⟩ args inst) :
    args = [] ∧ inst = ⟨premises.map encodePattern, encodePattern concl⟩ := by
  have hlen : args.length = 0 := h.admissible.length_eq
  cases args with
  | cons _ _ => simp at hlen
  | nil =>
      exact ⟨rfl, h.deterministic (gsltDecl_instantiates premises concl)⟩

/-! ### Exact `SignatureMap`, compilation, reflection, authority, and data-level read-back -/

/-- `SignatureMap` from `GSLTCalculus.signature definition` into `Systems.MM0.signature (gsltScope definition)`. -/
abbrev gsltToMM0Map (definition : ValidatedCalculusLanguageDef) :
    JudgmentDerivation.SignatureMap
      (GSLTCalculus.signature definition)
      (Systems.MM0.signature (gsltScope definition)) where
  judgment := encodePattern
  rule {pat} inf :=
    ⟨⟨(inf.premises.map encodePattern, encodePattern pat),
      BorrowedProofCursor.Rules.theoremApp (scope := gsltScope definition)
        (instantiation := ⟨inf.premises.map encodePattern, encodePattern pat⟩)
        (gsltTheorems_of_application inf.application)
        (gsltDecl_instantiates inf.premises pat)⟩, rfl⟩
  position _ p := ⟨p.down.val, Nat.lt_of_lt_of_eq p.down.isLt (List.length_map encodePattern)⟩
  hypothesis {_} inf p :=
    (List.getElem_map (f := encodePattern) (l := inf.premises) (i := p.down.val)
      (h := p.down.isLt)).symm

mutual

/-- Compile any Type-valued GSLT `InferenceChecker.Derivation` into a genuine MM0 `ProofWitness`. -/
def compileDerivation (definition : ValidatedCalculusLanguageDef) :
    {pat : Pattern} → InferenceChecker.Derivation definition pat → ProofWitness
  | _, .byRule inst _ children =>
      .theoremApp (encRuleInstanceNat inst) [] (compileDerivationList definition children)

def compileDerivationList (definition : ValidatedCalculusLanguageDef) :
    {premises : List Pattern} → DerivationList definition premises → List ProofWitness
  | _, .nil => []
  | _, .cons hd tl => compileDerivation definition hd :: compileDerivationList definition tl

end

mutual

/-- Every compiled derivation passes MM0's `ProofWitness.Checks` relation. -/
theorem compileDerivation_checks (definition : ValidatedCalculusLanguageDef) :
    ∀ {pat : Pattern} (d : InferenceChecker.Derivation definition pat),
      ProofWitness.Checks gsltTermSignature gsltDefinitions (gsltTheorems definition) [] []
        (compileDerivation definition d) (encodePattern pat)
  | pat, .byRule _ app children =>
      .theoremApp
        (gsltTheorems_of_application app)
        (gsltDecl_instantiates _ pat)
        (compileDerivationList_checks definition children)

theorem compileDerivationList_checks (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition) [] []
        (compileDerivationList definition ds) (premises.map encodePattern)
  | _, .nil => .nil
  | _, .cons hd tl =>
      .cons (compileDerivation_checks definition hd) (compileDerivationList_checks definition tl)

end

/-- Every compiled derivation is accepted by `Systems.MM0.checker (gsltScope definition)`. -/
theorem compileDerivation_accepted (definition : ValidatedCalculusLanguageDef) {pat : Pattern}
    (d : InferenceChecker.Derivation definition pat) :
    (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat)
      (compileDerivation definition d) = true :=
  (ProofWitness.check_iff _ _ _ _ _ _ _).mpr (compileDerivation_checks definition d)

mutual

/-- Exact proof-size preservation: `Cost.proofSize (compileDerivation d) = derivationSize d`. -/
theorem compileDerivation_proofSize (definition : ValidatedCalculusLanguageDef) :
    ∀ {pat : Pattern} (d : InferenceChecker.Derivation definition pat),
      Cost.proofSize (compileDerivation definition d) = GSLTProofs.derivationSize d
  | _, .byRule _ _ children => by
      simp [compileDerivation, Cost.proofSize, sizes, GSLTProofs.derivationSize,
        compileDerivationList_proofSize definition children]
      omega

theorem compileDerivationList_proofSize (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises),
      Cost.proofSizes (compileDerivationList definition ds) = GSLTProofs.derivationListSize ds
  | _, .nil => rfl
  | _, .cons hd tl => by
      simp [compileDerivationList, Cost.proofSizes, GSLTProofs.derivationListSize,
        compileDerivation_proofSize definition hd, compileDerivationList_proofSize definition tl]

end

theorem gslt_hyp_false {definition : ValidatedCalculusLanguageDef} {pat : Pattern}
    {idx : Nat} (ok : (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat) (.hyp idx) = true) :
    False := by
  have h := Systems.MM0.accepted_hyp ok
  simp [gsltScope] at h

theorem gslt_conversion_child_ok {definition : ValidatedCalculusLanguageDef} {pat : Pattern}
    {cw : ConvWitness} {child : ProofWitness}
    (ok : (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat) (.conversion cw child) = true) :
    (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat) child = true := by
  obtain ⟨left, sort, hconv, hchild⟩ := Systems.MM0.accepted_conversion ok
  have hsame : left = encodePattern pat :=
    Converts.eq_of_no_definitions (fun _ => rfl) (ConvWitness.conversion_sound hconv).derives
  exact Systems.MM0.checker_check_iff.mpr (hsame ▸ hchild)

theorem gslt_theoremApp_inv {definition : ValidatedCalculusLanguageDef} {pat : Pattern}
    {idx : Nat} {args : List Preterm} {children : List ProofWitness}
    (ok : (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat)
      (.theoremApp idx args children) = true) :
    ∃ ri premises,
      decRuleInstanceNatCanonical idx = some ri ∧
      instantiateRule? definition ri = some (premises, pat) ∧
      ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
        [] [] children (premises.map encodePattern) := by
  obtain ⟨inst, hti, hcl, hconcl⟩ := Systems.MM0.accepted_theoremApp ok
  obtain ⟨decl, hknown, hinst⟩ := Systems.MM0.theoremInstance?_eq_some_iff.mp hti
  obtain ⟨ri, premises, concl, rfl, happ, rfl⟩ := gsltTheorems_inv hknown
  obtain ⟨rfl, rfl⟩ := gsltDecl_instantiates_inv hinst
  have hpat : concl = pat := encodePattern_injective hconcl
  subst hpat
  exact ⟨ri, premises, decRuleInstanceNatCanonical_enc ri,
    instantiateRule?_eq_some_iff_application.mpr happ, hcl⟩

mutual

/-- Constructive, computable data-level read-back from ANY accepted MM0 `ProofWitness`
(including arbitrary redundant `.conversion` steps) directly to a Type-valued GSLT
`InferenceChecker.Derivation`. -/
def readBackGSLTMM0 (definition : ValidatedCalculusLanguageDef) :
    (pat : Pattern) → (w : ProofWitness) →
    (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat) w = true →
    InferenceChecker.Derivation definition pat
  | _, .hyp _, ok => False.elim (gslt_hyp_false ok)
  | pat, .conversion _ child, ok =>
      readBackGSLTMM0 definition pat child (gslt_conversion_child_ok ok)
  | pat, .theoremApp idx _ children, ok =>
      match hd : decRuleInstanceNatCanonical idx with
      | none =>
          False.elim (by
            obtain ⟨_, _, hri, _, _⟩ := gslt_theoremApp_inv ok
            rw [hd] at hri; cases hri)
      | some ri =>
          match hi : instantiateRule? definition ri with
          | none =>
              False.elim (by
                obtain ⟨ri', _, hri, hi', _⟩ := gslt_theoremApp_inv ok
                obtain rfl := Option.some.inj (hri.symm.trans hd)
                rw [hi] at hi'; cases hi')
          | some (premises, concl) =>
              have hinv : concl = pat ∧
                  ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
                    [] [] children (premises.map encodePattern) := by
                obtain ⟨ri', premises', hri, hi', hcl⟩ := gslt_theoremApp_inv ok
                obtain rfl := Option.some.inj (hri.symm.trans hd)
                have hpair := Option.some.inj (hi.symm.trans hi')
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
                exact ⟨rfl, hcl⟩
              have happ : RuleApplication definition ri premises pat :=
                hinv.1 ▸ instantiateRule?_eq_some_iff_application.mp hi
              .byRule ri happ (readBackGSLTMM0List definition premises children hinv.2)
termination_by _ w _ => sizeOf w

def readBackGSLTMM0List (definition : ValidatedCalculusLanguageDef) :
    (premises : List Pattern) → (children : List ProofWitness) →
    ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
      [] [] children (premises.map encodePattern) →
    DerivationList definition premises
  | [], [], _ => .nil
  | [], _ :: _, h => False.elim (by cases h)
  | _ :: _, [], h => False.elim (by cases h)
  | p :: ps, c :: cs, h =>
      have hhd : (Systems.MM0.checker (gsltScope definition)).check (encodePattern p) c = true := by
        cases h with
        | cons hc _ => exact (ProofWitness.check_iff _ _ _ _ _ _ _).mpr hc
      have htl : ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
          [] [] cs (ps.map encodePattern) := by
        cases h with
        | cons _ hrest => exact hrest
      .cons (readBackGSLTMM0 definition p c hhd) (readBackGSLTMM0List definition ps cs htl)
termination_by _ children _ => sizeOf children

end

mutual

/-- Exact node-for-node read-back round-trip on every compiled GSLT derivation. -/
theorem readBackGSLTMM0_compileDerivation (definition : ValidatedCalculusLanguageDef) :
    ∀ {pat : Pattern} (d : InferenceChecker.Derivation definition pat)
      (ok : (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat)
        (compileDerivation definition d) = true),
      readBackGSLTMM0 definition pat (compileDerivation definition d) ok = d
  | pat, .byRule inst app children, ok => by
      have hi : instantiateRule? definition inst = some (_, pat) :=
        instantiateRule?_eq_some_iff_application.mpr app
      have hih := readBackGSLTMM0List_compileDerivationList definition children
        (compileDerivationList_checks definition children)
      dsimp only [compileDerivation] at ok ⊢
      rw [readBackGSLTMM0.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decRuleInstanceNatCanonical_enc] at hnone; cases hnone
      · rename_i ri hri
        obtain rfl := Option.some.inj ((decRuleInstanceNatCanonical_enc inst).symm.trans hri)
        split
        · rename_i hnone; rw [hi] at hnone; cases hnone
        · rename_i ps concl hi'
          have hpair := Option.some.inj (hi'.symm.trans hi)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
          exact congrArg (InferenceChecker.Derivation.byRule inst app) hih

theorem readBackGSLTMM0List_compileDerivationList (definition : ValidatedCalculusLanguageDef) :
    ∀ {premises : List Pattern} (ds : DerivationList definition premises)
      (h : ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
        [] [] (compileDerivationList definition ds) (premises.map encodePattern)),
      readBackGSLTMM0List definition premises (compileDerivationList definition ds) h = ds
  | _, .nil, h => by dsimp only [compileDerivationList] at h ⊢; rw [readBackGSLTMM0List.eq_def]
  | _, .cons hd tl, h => by
      have ih1 := readBackGSLTMM0_compileDerivation definition hd (compileDerivation_accepted definition hd)
      have ih2 := readBackGSLTMM0List_compileDerivationList definition tl (compileDerivationList_checks definition tl)
      dsimp only [compileDerivationList] at h ⊢
      rw [readBackGSLTMM0List.eq_def]
      exact congr (congrArg DerivationList.cons ih1) ih2

end

mutual

/-- Every accepted MM0 `ProofWitness` has `Cost.proofSize` at least the tree size of its
read-back GSLT derivation (even with arbitrary redundant conversion steps). -/
theorem readBackGSLTMM0_size_le (definition : ValidatedCalculusLanguageDef) :
    ∀ (pat : Pattern) (w : ProofWitness)
      (ok : (Systems.MM0.checker (gsltScope definition)).check (encodePattern pat) w = true),
      GSLTProofs.derivationSize (readBackGSLTMM0 definition pat w ok) ≤ Cost.proofSize w
  | _, .hyp _, ok => False.elim (gslt_hyp_false ok)
  | pat, .conversion cw child, ok => by
      rw [readBackGSLTMM0]
      have ih := readBackGSLTMM0_size_le definition pat child (gslt_conversion_child_ok ok)
      simp only [Cost.proofSize]
      omega
  | pat, .theoremApp idx args children, ok => by
      rw [readBackGSLTMM0]
      split
      · rename_i hnone
        exact False.elim (by
          obtain ⟨_, _, hri, _, _⟩ := gslt_theoremApp_inv ok
          rw [hnone] at hri; cases hri)
      · rename_i ri hri
        split
        · rename_i hnone
          exact False.elim (by
            obtain ⟨ri', _, hri', hi', _⟩ := gslt_theoremApp_inv ok
            obtain rfl := Option.some.inj (hri'.symm.trans hri)
            rw [hnone] at hi'; cases hi')
        · rename_i premises concl hi
          have hcl : ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
              [] [] children (premises.map encodePattern) := by
            obtain ⟨ri', premises', hri', hi', hcl⟩ := gslt_theoremApp_inv ok
            obtain rfl := Option.some.inj (hri'.symm.trans hri)
            have hpair := Option.some.inj (hi.symm.trans hi')
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
            exact hcl
          have ih := readBackGSLTMM0List_size_le definition premises children hcl
          simp only [GSLTProofs.derivationSize, Cost.proofSize]
          omega
termination_by _ w _ => sizeOf w

theorem readBackGSLTMM0List_size_le (definition : ValidatedCalculusLanguageDef) :
    ∀ (premises : List Pattern) (children : List ProofWitness)
      (h : ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
        [] [] children (premises.map encodePattern)),
      GSLTProofs.derivationListSize (readBackGSLTMM0List definition premises children h) ≤
        Cost.proofSizes children
  | [], [], _ => by rw [readBackGSLTMM0List]; exact Nat.le_refl 0
  | [], _ :: _, h => False.elim (by cases h)
  | _ :: _, [], h => False.elim (by cases h)
  | p :: ps, c :: cs, h => by
      rw [readBackGSLTMM0List]
      simp only [GSLTProofs.derivationListSize, Cost.proofSizes]
      have hhd : (Systems.MM0.checker (gsltScope definition)).check (encodePattern p) c = true := by
        cases h with
        | cons hc _ => exact (ProofWitness.check_iff _ _ _ _ _ _ _).mpr hc
      have htl : ProofWitness.ChecksList gsltTermSignature gsltDefinitions (gsltTheorems definition)
          [] [] cs (ps.map encodePattern) := by
        cases h with
        | cons _ hrest => exact hrest
      have h1 := readBackGSLTMM0_size_le definition p c hhd
      have h2 := readBackGSLTMM0List_size_le definition ps cs htl
      omega
termination_by _ children _ => sizeOf children

end

/-- Exact reflection of provability along `gsltToMM0Map`. -/
theorem gsltToMM0Map_reflects (definition : ValidatedCalculusLanguageDef) :
    (gsltToMM0Map definition).Reflects := by
  intro pat hprov
  obtain ⟨w, accepted⟩ := (Systems.MM0.checker_authority (gsltScope definition)).complete
    (encodePattern pat) hprov
  exact (GSLTCalculus.provable_iff definition pat).mpr
    ⟨readBackGSLTMM0 definition pat w accepted⟩

/-- **Exact GSLT ↔ MM0 reflection theorem**: MM0 proves `encodePattern pat` in
`gsltScope definition` if and only if `pat` is provable in `GSLTCalculus.signature definition`. -/
theorem mm0_provable_iff_gslt_provable (definition : ValidatedCalculusLanguageDef) (pat : Pattern) :
    (Systems.MM0.signature (gsltScope definition)).Provable (encodePattern pat) ↔
      (GSLTCalculus.signature definition).Provable pat :=
  ((JudgmentDerivation.SignatureMap.reflects_iff (gsltToMM0Map definition)).mp
    (gsltToMM0Map_reflects definition) pat).symm

/-- **Exact `DeBruijn.through` authority**: outsourcing `GSLTCalculus` through MM0's own
checker (`Systems.MM0.checker`) has exact authority for GSLT provability. -/
theorem gslt_through_mm0_authority (definition : ValidatedCalculusLanguageDef) :
    (DeBruijn.through (Systems.MM0.checker (gsltScope definition)) (gsltToMM0Map definition)).Authority
      (GSLTCalculus.signature definition).Provable :=
  (DeBruijn.through_authority_iff
    (Systems.MM0.checker_authority (gsltScope definition))
    (gsltToMM0Map definition)).mpr (gsltToMM0Map_reflects definition)

/-- Constructive data-level `DeBruijn.ReadBack` for the full MM0 checker through `gsltToMM0Map`. -/
def gsltMM0ReadBack (definition : ValidatedCalculusLanguageDef) :
    DeBruijn.ReadBack (GSLTCalculus.signature definition)
      (DeBruijn.through (Systems.MM0.checker (gsltScope definition)) (gsltToMM0Map definition)) where
  read pat w accepted :=
    GSLTCalculus.toSignature definition (readBackGSLTMM0 definition pat w accepted)
  onto {pat} d := by
    let d0 := GSLTCalculus.ofSignature definition d
    refine ⟨compileDerivation definition d0, compileDerivation_accepted definition d0, ?_⟩
    rw [readBackGSLTMM0_compileDerivation]
    exact GSLTCalculus.toSignature_ofSignature definition d

/-- Direct bridge between native GSLT Q-DAG yields (`GSLTProofs.Yields`) and MM0 provability. -/
theorem gslt_qdag_iff_mm0 (definition : ValidatedCalculusLanguageDef)
    (m : GSLTProofs.Memory) (prior : Authority.Licensed (GSLTProofs.Rule definition) m.bank)
    (pat : Pattern) :
    GSLTProofs.Yields definition m pat ↔
      (Systems.MM0.signature (gsltScope definition)).Provable (encodePattern pat) :=
  (GSLTProofs.yields_iff definition m prior pat).trans
    (mm0_provable_iff_gslt_provable definition pat).symm

/-! ### Direct `DeBruijn.ReadBack.through` on the rule-indexed conversion-free MM0 step signature -/

/-- A rule-indexed conversion-free MM0 theorem-application step concluding `conclusion`. -/
structure MM0StepRule (scope : BorrowedProofCursor.Scope) (conclusion : Preterm) : Type where
  index : Nat
  declaration : TheoremDecl
  arguments : List Preterm
  hypotheses : List Preterm
  known : scope.theorems index = some declaration
  instantiates : TheoremDecl.Instantiates scope.signature scope.context declaration arguments
    ⟨hypotheses, conclusion⟩

/-- Rule-indexed conversion-free MM0 judgment signature (matching conversion-free `ProofWitness` trees). -/
abbrev mm0StepSignature (scope : BorrowedProofCursor.Scope) : JudgmentDerivation.Signature.{0} where
  Judgment := Preterm
  Rule := MM0StepRule scope
  Premise r := Fin r.hypotheses.length
  hypothesis r p := r.hypotheses[p]

mutual

/-- Boolean test whether a `ProofWitness` consists solely of theorem applications. -/
def isConversionFree : ProofWitness → Bool
  | .hyp _ => false
  | .theoremApp _ _ children => isConversionFreeList children
  | .conversion _ _ => false

def isConversionFreeList : List ProofWitness → Bool
  | [] => true
  | c :: cs => isConversionFree c && isConversionFreeList cs

end

/-- MM0 checker restricted to conversion-free theorem-application witnesses. -/
def mm0StepChecker (scope : BorrowedProofCursor.Scope) : Checker Preterm ProofWitness where
  check expr w := isConversionFree w && (Systems.MM0.checker scope).check expr w

theorem isConversionFree_get {children : List ProofWitness}
    (hlist : isConversionFreeList children = true) (i : Fin children.length) :
    isConversionFree (children.get i) = true := by
  induction children with
  | nil => exact i.elim0
  | cons hd tl ih =>
      simp only [isConversionFreeList, Bool.and_eq_true] at hlist
      rcases i with ⟨_ | j, hj⟩
      · exact hlist.1
      · exact ih hlist.2 ⟨j, Nat.lt_of_succ_lt_succ hj⟩

def readMM0Step (scope : BorrowedProofCursor.Scope) :
    (expr : Preterm) → (w : ProofWitness) →
    (mm0StepChecker scope).check expr w = true →
    JudgmentDerivation.Derivation (mm0StepSignature scope) expr
  | _, .hyp _, ok => False.elim (by simp [mm0StepChecker, isConversionFree] at ok)
  | _, .conversion _ _, ok => False.elim (by simp [mm0StepChecker, isConversionFree] at ok)
  | expr, .theoremApp idx args children, ok =>
      match hth : scope.theorems idx with
      | none =>
          False.elim (by
            have ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp ok
            obtain ⟨_, hti, _, _⟩ := Systems.MM0.accepted_theoremApp hchk
            obtain ⟨_, hk, _⟩ := Systems.MM0.theoremInstance?_eq_some_iff.mp hti
            rw [hth] at hk; cases hk)
      | some decl =>
          match hinst : decl.instantiate? scope.signature scope.context args with
          | none =>
              False.elim (by
                have ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp ok
                obtain ⟨_, hti, _, _⟩ := Systems.MM0.accepted_theoremApp hchk
                obtain ⟨_, hk, hi⟩ := Systems.MM0.theoremInstance?_eq_some_iff.mp hti
                obtain rfl := Option.some.inj (hk.symm.trans hth)
                rw [hi.eval] at hinst; cases hinst)
          | some inst =>
              have hceq : inst.conclusion = expr := by
                have ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp ok
                obtain ⟨_, hti, _, hconcl⟩ := Systems.MM0.accepted_theoremApp hchk
                obtain ⟨_, hk, hi⟩ := Systems.MM0.theoremInstance?_eq_some_iff.mp hti
                obtain rfl := Option.some.inj (hk.symm.trans hth)
                have heq := Option.some.inj (hi.eval.symm.trans hinst)
                rw [← heq]; exact hconcl
              have hcf : isConversionFreeList children = true :=
                (Bool.and_eq_true_iff.mp ok).1
              have hcl : ProofWitness.ChecksList scope.signature scope.definitions scope.theorems
                  scope.context scope.hypotheses children inst.hypotheses := by
                have ⟨_, hchk⟩ := Bool.and_eq_true_iff.mp ok
                obtain ⟨_, hti, hcl, _⟩ := Systems.MM0.accepted_theoremApp hchk
                obtain ⟨_, hk, hi⟩ := Systems.MM0.theoremInstance?_eq_some_iff.mp hti
                obtain rfl := Option.some.inj (hk.symm.trans hth)
                have heq := Option.some.inj (hi.eval.symm.trans hinst)
                rw [← heq]; exact hcl
              have hrel : TheoremDecl.Instantiates scope.signature scope.context decl args
                  ⟨inst.hypotheses, expr⟩ := by
                rw [← hceq]
                exact (TheoremDecl.instantiate_eq_some_iff _ _ _ _ _).mp hinst
              .node ⟨idx, decl, args, inst.hypotheses, hth, hrel⟩ fun p =>
                have hlt : p.val < children.length := by rw [hcl.length_eq]; exact p.isLt
                have hcfp : isConversionFree (children.get ⟨p.val, hlt⟩) = true :=
                  isConversionFree_get hcf ⟨p.val, hlt⟩
                have hchkp : (Systems.MM0.checker scope).check inst.hypotheses[p] (children.get ⟨p.val, hlt⟩) = true :=
                  Systems.MM0.checker_check_iff.mpr
                    (Systems.MM0.checksList_get hcl hlt p.isLt)
                readMM0Step scope inst.hypotheses[p] (children.get ⟨p.val, hlt⟩)
                  (Bool.and_eq_true_iff.mpr ⟨hcfp, hchkp⟩)
termination_by _ w _ => sizeOf w
decreasing_by
  exact Nat.lt_of_lt_of_le (List.sizeOf_get _ _) (by simp +arith)

theorem readMM0Step_congr {scope : BorrowedProofCursor.Scope} {expr : Preterm}
    {w₁ w₂ : ProofWitness} (heq : w₁ = w₂)
    (ok₁ : (mm0StepChecker scope).check expr w₁ = true)
    (ok₂ : (mm0StepChecker scope).check expr w₂ = true) :
    readMM0Step scope expr w₁ ok₁ = readMM0Step scope expr w₂ ok₂ := by
  subst heq; rfl

/-- Constructive `DeBruijn.ReadBack` for `mm0StepChecker scope` into `mm0StepSignature scope`. -/
def mm0StepReadBack (scope : BorrowedProofCursor.Scope) :
    DeBruijn.ReadBack (mm0StepSignature scope) (mm0StepChecker scope) where
  read := readMM0Step scope
  onto {expr} d := by
    induction d with
    | node r _ ih =>
        choose ws okw same using ih
        let children : List ProofWitness := List.ofFn ws
        have hcf : isConversionFreeList children = true := by
          have aux : ∀ {n : Nat} (f : Fin n → ProofWitness),
              (∀ i, isConversionFree (f i) = true) → isConversionFreeList (List.ofFn f) = true := by
            intro n
            induction n with
            | zero => intro _ _; rfl
            | succ n ihf =>
                intro f hf
                simp only [List.ofFn_succ, isConversionFreeList, Bool.and_eq_true]
                exact ⟨hf 0, ihf (fun i => f i.succ) (fun i => hf i.succ)⟩
          exact aux ws fun i => (Bool.and_eq_true_iff.mp (okw i)).1
        have hcl : ProofWitness.ChecksList scope.signature scope.definitions scope.theorems
            scope.context scope.hypotheses children r.hypotheses :=
          Systems.MM0.checksList_of_get List.length_ofFn fun i _ hi => by
            rw [List.get_ofFn]
            exact Systems.MM0.checker_check_iff.mp (Bool.and_eq_true_iff.mp (okw ⟨i, hi⟩)).2
        have hchk : (Systems.MM0.checker scope).check _ (.theoremApp r.index r.arguments children) = true :=
          Systems.MM0.checker_check_iff.mpr (.theoremApp r.known r.instantiates hcl)
        have hok : (mm0StepChecker scope).check _ (.theoremApp r.index r.arguments children) = true :=
          Bool.and_eq_true_iff.mpr ⟨hcf, hchk⟩
        refine ⟨.theoremApp r.index r.arguments children, hok, ?_⟩
        rw [readMM0Step]
        split
        · rename_i hnone; rw [r.known] at hnone; cases hnone
        · rename_i decl hth
          obtain rfl := Option.some.inj (hth.symm.trans r.known)
          split
          · rename_i hnone; rw [r.instantiates.eval] at hnone; cases hnone
          · rename_i inst hinst
            have hinstEq : inst = ⟨r.hypotheses, _⟩ :=
              Option.some.inj (hinst.symm.trans r.instantiates.eval)
            cases inst with
            | mk hyps concl =>
                obtain ⟨rfl, rfl⟩ := TheoremInstance.mk.inj hinstEq
                cases r
                dsimp only
                congr 1
                funext p
                exact (readMM0Step_congr (List.get_ofFn ws _) _ _).trans (same p)

/-- Adequate `SignatureMap` from `GSLTCalculus.signature definition` into `mm0StepSignature (gsltScope definition)`. -/
abbrev gsltToMM0StepMap (definition : ValidatedCalculusLanguageDef) :
    JudgmentDerivation.SignatureMap
      (GSLTCalculus.signature definition)
      (mm0StepSignature (gsltScope definition)) where
  judgment := encodePattern
  rule {pat} inf :=
    ⟨encRuleInstanceNat inf.ruleInstance,
      ⟨[], inf.premises.map encodePattern, encodePattern pat⟩,
      [],
      inf.premises.map encodePattern,
      gsltTheorems_of_application inf.application,
      gsltDecl_instantiates inf.premises pat⟩
  position inf p := ⟨p.val, by simpa using p.isLt⟩
  hypothesis {pat} inf p := by
    change encodePattern inf.premises[p.val] = (inf.premises.map encodePattern)[p.val]
    simp

/-- **Derivation-level adequacy**: `gsltToMM0StepMap definition` is bijective on rules and
premise positions at every GSLT judgment. -/
theorem gsltToMM0StepMap_adequate (definition : ValidatedCalculusLanguageDef) :
    (gsltToMM0StepMap definition).Adequate where
  rules pat := by
    constructor
    · intro inf₁ inf₂ heq
      have hidx : encRuleInstanceNat inf₁.ruleInstance = encRuleInstanceNat inf₂.ruleInstance :=
        congrArg MM0StepRule.index heq
      have hri : inf₁.ruleInstance = inf₂.ruleInstance := encRuleInstanceNat_injective hidx
      cases inf₁ with
      | mk ri₁ ps₁ app₁ =>
          cases inf₂ with
          | mk ri₂ ps₂ app₂ =>
              dsimp only at hri
              subst hri
              have ⟨hps, _⟩ := app₁.outputs_unique app₂
              subst hps
              rfl
    · intro r
      rcases r with ⟨idx, decl, args, hyps, hknown, hinst⟩
      obtain ⟨ri, premises, concl, rfl, happ, rfl⟩ := gsltTheorems_inv hknown
      obtain ⟨rfl, hinstEq⟩ := gsltDecl_instantiates_inv hinst
      have ⟨hhyps, hconcl⟩ := TheoremInstance.mk.inj hinstEq
      subst hhyps
      have hpat : concl = pat := encodePattern_injective hconcl.symm
      subst hpat
      exact ⟨⟨ri, premises, happ⟩, rfl⟩
  positions inf := by
    constructor
    · intro p₁ p₂ h
      have hv : p₁.val = p₂.val := congrArg (Fin.val (n := inf.premises.length)) h
      exact Fin.ext hv
    · intro q
      refine ⟨⟨q.val, ?_⟩, Fin.ext rfl⟩
      simp

/-- **Direct `Criterion.DeBruijn.ReadBack.through` instantiation**: transporting MM0's
conversion-free step read-back along the adequate map `gsltToMM0StepMap definition`. -/
noncomputable def readBack_through_gslt (definition : ValidatedCalculusLanguageDef) :
    DeBruijn.ReadBack (GSLTCalculus.signature definition)
      (DeBruijn.through (mm0StepChecker (gsltScope definition)) (gsltToMM0StepMap definition)) :=
  (mm0StepReadBack (gsltScope definition)).through (gsltToMM0StepMap_adequate definition)

end PatternEncoding

/-! ## Section 2: Higher-order binder-scoped recorded equality to MM0 with real conversions -/

section ScopedEqExport

open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.Nominal (Names)
open Mettapedia.GSLT.LanguageDef.QDagPresentation (ScopedSort LayoutTable LayoutTerm LayoutArgs)

/-! ### Discrete signature codec and intrinsic de Bruijn / `Names` coders -/

/-- Computable injective codec for sorts and operators of any binding signature `S`. -/
structure BindingCodec (S : Mettapedia.OSLF.Binding.Signature) : Type where
  encSrt : S.Srt → Nat
  decSrt? : Nat → Option S.Srt
  dec_encSrt : ∀ s, decSrt? (encSrt s) = some s
  encOp : {s : S.Srt} → S.Op s → Nat
  decOp? : (s : S.Srt) → Nat → Option (S.Op s)
  dec_encOp : ∀ {s} (op : S.Op s), decOp? s (encOp op) = some op

def varToNat {Srt : Type} : {Γ : List Srt} → {s : Srt} → Var Γ s → Nat
  | _, _, .zero => 0
  | _, _, .succ v => varToNat v + 1

def varOfNat? {Srt : Type} [DecidableEq Srt] :
    (Γ : List Srt) → (s : Srt) → Nat → Option (Var Γ s)
  | [], _, _ => none
  | t :: _, s, 0 => if h : t = s then some (h ▸ .zero) else none
  | _ :: Γ, s, n + 1 => (varOfNat? Γ s n).map .succ

theorem varOfNat?_varToNat {Srt : Type} [DecidableEq Srt] :
    ∀ {Γ : List Srt} {s : Srt} (v : Var Γ s), varOfNat? Γ s (varToNat v) = some v
  | _, _, .zero => by simp [varToNat, varOfNat?]
  | _, _, .succ v => by simp [varToNat, varOfNat?, varOfNat?_varToNat v]

theorem varToNat_injective {Srt : Type} :
    ∀ {Γ : List Srt} {s : Srt} {v w : Var Γ s}, varToNat v = varToNat w → v = w
  | _, _, .zero, .zero, _ => rfl
  | _, _, .succ _, .succ _, h => congrArg Var.succ (varToNat_injective (Nat.succ.inj h))

def namesToNatList {σ : Type} : {bs : List σ} → Names bs → List Nat
  | _, .nil => []
  | _, .cons n rest => n :: namesToNatList rest

def namesOfNatList? {σ : Type} : (bs : List σ) → List Nat → Option (Names bs)
  | [], [] => some .nil
  | _ :: bs, n :: ns => (namesOfNatList? bs ns).map (.cons n)
  | _, _ => none

theorem namesOfNatList?_namesToNatList {σ : Type} :
    ∀ {bs : List σ} (xs : Names bs), namesOfNatList? bs (namesToNatList xs) = some xs
  | _, .nil => rfl
  | _, .cons n rest => by simp [namesToNatList, namesOfNatList?, namesOfNatList?_namesToNatList rest]

theorem namesToNatList_injective {σ : Type} {bs : List σ} {xs ys : Names bs}
    (h : namesToNatList xs = namesToNatList ys) : xs = ys := by
  have hd := congrArg (namesOfNatList? bs) h
  rw [namesOfNatList?_namesToNatList, namesOfNatList?_namesToNatList] at hd
  exact Option.some.inj hd

/-! ### Fixed 10-sort, 19-constructor MM0 signature and `eqNamedApp := eqCoreApp` definition -/

abbrev eqSeqSort : Nat := 0
abbrev eqNatSort : Nat := 1
abbrev eqNatListSort : Nat := 2
abbrev eqTermSort : Nat := 3
abbrev eqTermListSort : Nat := 4
abbrev eqHypTermSort : Nat := 5
abbrev eqHypTermListSort : Nat := 6
abbrev eqClaimSort : Nat := 7
abbrev eqClaimListSort : Nat := 8
abbrev eqScopeSort : Nat := 9

def eqSorts : SortSignature
  | 0 => some { provable := true }
  | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => some {}
  | _ => none

abbrev eqSymNat0 : Nat := 0
abbrev eqSymNatOdd : Nat := 1
abbrev eqSymNatEven : Nat := 2
abbrev eqSymNatNil : Nat := 3
abbrev eqSymNatCons : Nat := 4
abbrev eqSymCoreVar : Nat := 5
abbrev eqSymCoreApp : Nat := 6
abbrev eqSymNamedApp : Nat := 7
abbrev eqSymTermNil : Nat := 8
abbrev eqSymTermCons : Nat := 9
abbrev eqSymHypVar : Nat := 10
abbrev eqSymHypApp : Nat := 11
abbrev eqSymHypTermNil : Nat := 12
abbrev eqSymHypTermCons : Nat := 13
abbrev eqSymScopedSort : Nat := 14
abbrev eqSymClaim : Nat := 15
abbrev eqSymClaimNil : Nat := 16
abbrev eqSymClaimCons : Nat := 17
abbrev eqSymSeq : Nat := 18

def eqTermSpecs : List (List Nat × Nat) :=
  [ ([], eqNatSort)                                                       -- 0: nat0
  , ([eqNatSort], eqNatSort)                                              -- 1: natOdd
  , ([eqNatSort], eqNatSort)                                              -- 2: natEven
  , ([], eqNatListSort)                                                   -- 3: natNil
  , ([eqNatSort, eqNatListSort], eqNatListSort)                           -- 4: natCons
  , ([eqNatSort], eqTermSort)                                             -- 5: coreVar
  , ([eqNatSort, eqTermListSort], eqTermSort)                             -- 6: coreApp
  , ([eqNatSort, eqNatListSort, eqTermListSort], eqTermSort)              -- 7: namedApp (defined!)
  , ([], eqTermListSort)                                                  -- 8: termNil
  , ([eqTermSort, eqTermListSort], eqTermListSort)                        -- 9: termCons
  , ([eqNatSort], eqHypTermSort)                                          -- 10: hypVar
  , ([eqNatSort, eqNatListSort, eqHypTermListSort], eqHypTermSort)        -- 11: hypApp
  , ([], eqHypTermListSort)                                               -- 12: hypTermNil
  , ([eqHypTermSort, eqHypTermListSort], eqHypTermListSort)               -- 13: hypTermCons
  , ([eqNatListSort, eqNatSort], eqScopeSort)                             -- 14: scopedSort
  , ([eqScopeSort, eqHypTermSort, eqHypTermSort], eqClaimSort)            -- 15: claim
  , ([], eqClaimListSort)                                                 -- 16: claimNil
  , ([eqClaimSort, eqClaimListSort], eqClaimListSort)                     -- 17: claimCons
  , ([eqClaimListSort, eqScopeSort, eqTermSort, eqTermSort], eqSeqSort)   -- 18: seq
  ]

/-- Fixed 19-constructor MM0 `TermSignature` for higher-order binder-scoped recorded equality. -/
def eqTermSignature : TermSignature := fun idx =>
  (eqTermSpecs[idx]?).map fun spec => mkRegularTermDecl spec.1 spec.2

/-- Genuine non-empty MM0 `Definition.Signature`: `eqNamedApp op names args := eqCoreApp op args`,
erasing surface binder spellings on active terms while leaving local hypothesis records untouched. -/
def eqDefinitions : Definition.Signature
  | 7 => some ⟨[], Preterm.applyArgs (.term eqSymCoreApp) [.var 0, .var 2]⟩
  | _ => none

theorem eqDefinitions_body_hasType :
    Preterm.HasType eqTermSignature
      (mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort).arguments
      (Preterm.applyArgs (.term eqSymCoreApp) [.var 0, .var 2]) [] eqTermSort :=
  .regular
    (.regular
      (.term (show eqTermSignature eqSymCoreApp =
        some (mkRegularTermDecl [eqNatSort, eqTermListSort] eqTermSort) from rfl))
      (.var (index := 0) (binder := .regular eqNatSort ∅) rfl))
    (.var (index := 2) (binder := .regular eqTermListSort ∅) rfl)

/-! ### Lowering higher-order `LayoutTerm` and `HypScopedEq` to MM0 `Preterm` -/

def encodeEqNat : Nat → Preterm
  | 0 => .term eqSymNat0
  | n + 1 =>
      if (n + 1) % 2 = 1 then
        .app (.term eqSymNatOdd) (encodeEqNat (n / 2))
      else
        .app (.term eqSymNatEven) (encodeEqNat ((n - 1) / 2))
termination_by n => n

def decodeEqNat? : Preterm → Option Nat
  | .term 0 => some 0
  | .app (.term 1) x => (decodeEqNat? x).map fun k => 2 * k + 1
  | .app (.term 2) x => (decodeEqNat? x).map fun k => 2 * k + 2
  | _ => none

theorem decodeEqNat?_encodeEqNat (n : Nat) : decodeEqNat? (encodeEqNat n) = some n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rw [encodeEqNat]; rfl
      | succ m =>
          rw [encodeEqNat]
          by_cases hodd : (m + 1) % 2 = 1
          · simp only [hodd, ↓reduceIte, decodeEqNat?]
            rw [ih (m / 2) (by omega)]
            simp only [Option.map_some, Option.some.injEq]; omega
          · simp only [hodd, ↓reduceIte, decodeEqNat?]
            rw [ih ((m - 1) / 2) (by omega)]
            simp only [Option.map_some, Option.some.injEq]; omega

theorem encodeEqNat_injective : Function.Injective encodeEqNat := by
  intro a b h
  have hd := congrArg decodeEqNat? h
  rw [decodeEqNat?_encodeEqNat, decodeEqNat?_encodeEqNat] at hd
  exact Option.some.inj hd

theorem encodeEqNat_hasType (ctx : Context) (n : Nat) :
    Preterm.HasType eqTermSignature ctx (encodeEqNat n) [] eqNatSort := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero =>
          rw [encodeEqNat]
          exact .term (show eqTermSignature eqSymNat0 = some (mkRegularTermDecl [] eqNatSort) from rfl)
      | succ m =>
          rw [encodeEqNat]
          by_cases hodd : (m + 1) % 2 = 1
          · simp only [hodd, ↓reduceIte]
            exact .regular
              (.term (show eqTermSignature eqSymNatOdd = some (mkRegularTermDecl [eqNatSort] eqNatSort) from rfl))
              (ih (m / 2) (by omega))
          · simp only [hodd, ↓reduceIte]
            exact .regular
              (.term (show eqTermSignature eqSymNatEven = some (mkRegularTermDecl [eqNatSort] eqNatSort) from rfl))
              (ih ((m - 1) / 2) (by omega))

def encodeEqNatList : List Nat → Preterm
  | [] => .term eqSymNatNil
  | x :: xs => Preterm.applyArgs (.term eqSymNatCons) [encodeEqNat x, encodeEqNatList xs]

def decodeEqNatList? : Preterm → Option (List Nat)
  | .term 3 => some []
  | .app (.app (.term 4) hd) tl => do
      let x ← decodeEqNat? hd
      let xs ← decodeEqNatList? tl
      pure (x :: xs)
  | _ => none

theorem decodeEqNatList?_encodeEqNatList (xs : List Nat) :
    decodeEqNatList? (encodeEqNatList xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [encodeEqNatList, Preterm.applyArgs, decodeEqNatList?, decodeEqNat?_encodeEqNat, ih]

theorem encodeEqNatList_injective : Function.Injective encodeEqNatList := by
  intro a b h
  have hd := congrArg decodeEqNatList? h
  rw [decodeEqNatList?_encodeEqNatList, decodeEqNatList?_encodeEqNatList] at hd
  exact Option.some.inj hd

theorem encodeEqNatList_hasType (ctx : Context) (xs : List Nat) :
    Preterm.HasType eqTermSignature ctx (encodeEqNatList xs) [] eqNatListSort := by
  induction xs with
  | nil =>
      exact .term (show eqTermSignature eqSymNatNil = some (mkRegularTermDecl [] eqNatListSort) from rfl)
  | cons x xs ih =>
      exact .regular
        (.regular
          (.term (show eqTermSignature eqSymNatCons =
            some (mkRegularTermDecl [eqNatSort, eqNatListSort] eqNatListSort) from rfl))
          (encodeEqNat_hasType ctx x))
        ih

section Lowering

variable {S : Mettapedia.OSLF.Binding.Signature} (codec : BindingCodec S)

mutual

/-- Nameless/de Bruijn lowering of core `Binding.Term`s into MM0 `Preterm` (`eqCoreApp`). -/
def encodeCoreTerm : {Γ : Ctx S} → {s : S.Srt} → Term S Γ s → Preterm
  | _, _, .var v => .app (.term eqSymCoreVar) (encodeEqNat (varToNat v))
  | _, _, .op op args =>
      Preterm.applyArgs (.term eqSymCoreApp) [encodeEqNat (codec.encOp op), encodeCoreArgs args]

def encodeCoreArgs : {as : List (MetaArity S)} → {Γ : Ctx S} → Args S as Γ → Preterm
  | _, _, .nil => .term eqSymTermNil
  | _, _, .cons hd tl =>
      Preterm.applyArgs (.term eqSymTermCons) [encodeCoreTerm hd, encodeCoreArgs tl]

end

mutual

/-- Name-preserving lowering of `LayoutTerm` into MM0 `Preterm` using the defined constructor
`eqNamedApp`, which unfolds to `eqCoreApp` via `eqDefinitions`. -/
def encodeLayoutTerm {T : LayoutTable S} :
    {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Preterm
  | _, _, .var v => .app (.term eqSymCoreVar) (encodeEqNat (varToNat v))
  | _, _, .app op names args =>
      Preterm.applyArgs (.term eqSymNamedApp)
        [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names), encodeLayoutArgs args]

def encodeLayoutArgs {T : LayoutTable S} :
    {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → Preterm
  | _, _, .nil => .term eqSymTermNil
  | _, _, .cons hd tl =>
      Preterm.applyArgs (.term eqSymTermCons) [encodeLayoutTerm hd, encodeLayoutArgs tl]

end

mutual

/-- Definition-free lowering of `LayoutTerm` for frozen local hypothesis records (`eqHypTermSort`). -/
def encodeHypLayoutTerm {T : LayoutTable S} :
    {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Preterm
  | _, _, .var v => .app (.term eqSymHypVar) (encodeEqNat (varToNat v))
  | _, _, .app op names args =>
      Preterm.applyArgs (.term eqSymHypApp)
        [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names), encodeHypLayoutArgs args]

def encodeHypLayoutArgs {T : LayoutTable S} :
    {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → Preterm
  | _, _, .nil => .term eqSymHypTermNil
  | _, _, .cons hd tl =>
      Preterm.applyArgs (.term eqSymHypTermCons) [encodeHypLayoutTerm hd, encodeHypLayoutArgs tl]

end

def encodeScopedSort (p : ScopedSort S) : Preterm :=
  Preterm.applyArgs (.term eqSymScopedSort) [encodeEqNatList (p.1.map codec.encSrt), encodeEqNat (codec.encSrt p.2)]

def encodeScopedEqClaim {T : LayoutTable S} (c : ScopedEqClaim T) : Preterm :=
  Preterm.applyArgs (.term eqSymClaim)
    [encodeScopedSort codec c.scope, encodeHypLayoutTerm codec c.lhs, encodeHypLayoutTerm codec c.rhs]

def encodeClaimList {T : LayoutTable S} : List (ScopedEqClaim T) → Preterm
  | [] => .term eqSymClaimNil
  | c :: cs => Preterm.applyArgs (.term eqSymClaimCons) [encodeScopedEqClaim codec c, encodeClaimList cs]

def encodeHypScopedEq {T : LayoutTable S} (j : HypScopedEq T) : Preterm :=
  Preterm.applyArgs (.term eqSymSeq)
    [encodeClaimList codec j.hyps, encodeScopedSort codec j.claim.scope,
      encodeLayoutTerm codec j.claim.lhs, encodeLayoutTerm codec j.claim.rhs]

/-! ### Typing of all lowered higher-order equality expressions -/

mutual

theorem encodeCoreTerm_hasType (ctx : Context) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : Term S Γ s),
      Preterm.HasType eqTermSignature ctx (encodeCoreTerm codec t) [] eqTermSort
  | _, _, .var v =>
      .regular (.term (show eqTermSignature eqSymCoreVar =
        some (mkRegularTermDecl [eqNatSort] eqTermSort) from rfl))
        (encodeEqNat_hasType ctx (varToNat v))
  | _, _, .op op args =>
      .regular
        (.regular (.term (show eqTermSignature eqSymCoreApp =
          some (mkRegularTermDecl [eqNatSort, eqTermListSort] eqTermSort) from rfl))
          (encodeEqNat_hasType ctx (codec.encOp op)))
        (encodeCoreArgs_hasType ctx args)

theorem encodeCoreArgs_hasType (ctx : Context) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : Args S as Γ),
      Preterm.HasType eqTermSignature ctx (encodeCoreArgs codec args) [] eqTermListSort
  | _, _, .nil =>
      .term (show eqTermSignature eqSymTermNil = some (mkRegularTermDecl [] eqTermListSort) from rfl)
  | _, _, .cons hd tl =>
      .regular
        (.regular (.term (show eqTermSignature eqSymTermCons =
          some (mkRegularTermDecl [eqTermSort, eqTermListSort] eqTermListSort) from rfl))
          (encodeCoreTerm_hasType ctx hd))
        (encodeCoreArgs_hasType ctx tl)

end

mutual

theorem encodeLayoutTerm_hasType {T : LayoutTable S} (ctx : Context) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      Preterm.HasType eqTermSignature ctx (encodeLayoutTerm codec t) [] eqTermSort
  | _, _, .var v =>
      .regular (.term (show eqTermSignature eqSymCoreVar =
        some (mkRegularTermDecl [eqNatSort] eqTermSort) from rfl))
        (encodeEqNat_hasType ctx (varToNat v))
  | _, _, .app op names args =>
      .regular
        (.regular
          (.regular (.term (show eqTermSignature eqSymNamedApp =
            some (mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort) from rfl))
            (encodeEqNat_hasType ctx (codec.encOp op)))
          (encodeEqNatList_hasType ctx (namesToNatList names)))
        (encodeLayoutArgs_hasType ctx args)

theorem encodeLayoutArgs_hasType {T : LayoutTable S} (ctx : Context) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      Preterm.HasType eqTermSignature ctx (encodeLayoutArgs codec args) [] eqTermListSort
  | _, _, .nil =>
      .term (show eqTermSignature eqSymTermNil = some (mkRegularTermDecl [] eqTermListSort) from rfl)
  | _, _, .cons hd tl =>
      .regular
        (.regular (.term (show eqTermSignature eqSymTermCons =
          some (mkRegularTermDecl [eqTermSort, eqTermListSort] eqTermListSort) from rfl))
          (encodeLayoutTerm_hasType ctx hd))
        (encodeLayoutArgs_hasType ctx tl)

end

mutual

theorem encodeHypLayoutTerm_hasType {T : LayoutTable S} (ctx : Context) :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      Preterm.HasType eqTermSignature ctx (encodeHypLayoutTerm codec t) [] eqHypTermSort
  | _, _, .var v =>
      .regular (.term (show eqTermSignature eqSymHypVar =
        some (mkRegularTermDecl [eqNatSort] eqHypTermSort) from rfl))
        (encodeEqNat_hasType ctx (varToNat v))
  | _, _, .app op names args =>
      .regular
        (.regular
          (.regular (.term (show eqTermSignature eqSymHypApp =
            some (mkRegularTermDecl [eqNatSort, eqNatListSort, eqHypTermListSort] eqHypTermSort) from rfl))
            (encodeEqNat_hasType ctx (codec.encOp op)))
          (encodeEqNatList_hasType ctx (namesToNatList names)))
        (encodeHypLayoutArgs_hasType ctx args)

theorem encodeHypLayoutArgs_hasType {T : LayoutTable S} (ctx : Context) :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      Preterm.HasType eqTermSignature ctx (encodeHypLayoutArgs codec args) [] eqHypTermListSort
  | _, _, .nil =>
      .term (show eqTermSignature eqSymHypTermNil = some (mkRegularTermDecl [] eqHypTermListSort) from rfl)
  | _, _, .cons hd tl =>
      .regular
        (.regular (.term (show eqTermSignature eqSymHypTermCons =
          some (mkRegularTermDecl [eqHypTermSort, eqHypTermListSort] eqHypTermListSort) from rfl))
          (encodeHypLayoutTerm_hasType ctx hd))
        (encodeHypLayoutArgs_hasType ctx tl)

end

theorem encodeScopedSort_hasType (ctx : Context) (p : ScopedSort S) :
    Preterm.HasType eqTermSignature ctx (encodeScopedSort codec p) [] eqScopeSort :=
  .regular
    (.regular (.term (show eqTermSignature eqSymScopedSort =
      some (mkRegularTermDecl [eqNatListSort, eqNatSort] eqScopeSort) from rfl))
      (encodeEqNatList_hasType ctx (p.1.map codec.encSrt)))
    (encodeEqNat_hasType ctx (codec.encSrt p.2))

theorem encodeScopedEqClaim_hasType {T : LayoutTable S} (ctx : Context) (c : ScopedEqClaim T) :
    Preterm.HasType eqTermSignature ctx (encodeScopedEqClaim codec c) [] eqClaimSort :=
  .regular
    (.regular
      (.regular (.term (show eqTermSignature eqSymClaim =
        some (mkRegularTermDecl [eqScopeSort, eqHypTermSort, eqHypTermSort] eqClaimSort) from rfl))
        (encodeScopedSort_hasType codec ctx c.scope))
      (encodeHypLayoutTerm_hasType codec ctx c.lhs))
    (encodeHypLayoutTerm_hasType codec ctx c.rhs)

theorem encodeClaimList_hasType {T : LayoutTable S} (ctx : Context) :
    ∀ (cs : List (ScopedEqClaim T)),
      Preterm.HasType eqTermSignature ctx (encodeClaimList codec cs) [] eqClaimListSort
  | [] =>
      .term (show eqTermSignature eqSymClaimNil = some (mkRegularTermDecl [] eqClaimListSort) from rfl)
  | c :: cs =>
      .regular
        (.regular (.term (show eqTermSignature eqSymClaimCons =
          some (mkRegularTermDecl [eqClaimSort, eqClaimListSort] eqClaimListSort) from rfl))
          (encodeScopedEqClaim_hasType codec ctx c))
        (encodeClaimList_hasType ctx cs)

theorem encodeHypScopedEq_hasType {T : LayoutTable S} (ctx : Context) (j : HypScopedEq T) :
    Preterm.HasType eqTermSignature ctx (encodeHypScopedEq codec j) [] eqSeqSort :=
  .regular
    (.regular
      (.regular
        (.regular (.term (show eqTermSignature eqSymSeq =
          some (mkRegularTermDecl [eqClaimListSort, eqScopeSort, eqTermSort, eqTermSort] eqSeqSort) from rfl))
          (encodeClaimList_hasType codec ctx j.hyps))
        (encodeScopedSort_hasType codec ctx j.claim.scope))
      (encodeLayoutTerm_hasType codec ctx j.claim.lhs))
    (encodeLayoutTerm_hasType codec ctx j.claim.rhs)

theorem encodeHypScopedEq_substitutes {T : LayoutTable S} (σ : Substitution) (j : HypScopedEq T) :
    Preterm.Substitutes σ (encodeHypScopedEq codec j) (encodeHypScopedEq codec j) := by
  have hv : Preterm.VarsBelow 0 (encodeHypScopedEq codec j) :=
    (encodeHypScopedEq_hasType codec [] j).varsBelow
  have hsub : (encodeHypScopedEq codec j).substitute σ = some (encodeHypScopedEq codec j) := by
    rw [Preterm.substitute_congr σ Substitution.identity _ (fun idx hoc =>
      absurd (hv.occurs_lt hoc) (Nat.not_lt_zero idx))]
    exact Preterm.substitute_identity _
  exact Preterm.substitute_sound hsub

/-! ### Injectivity of core and layout term encodings -/

section DecInjective

theorem encSrt_injective : Function.Injective codec.encSrt := by
  intro a b h
  have hd := congrArg codec.decSrt? h
  rw [codec.dec_encSrt, codec.dec_encSrt] at hd
  exact Option.some.inj hd

theorem encOp_injective {s : S.Srt} : Function.Injective (codec.encOp (s := s)) := by
  intro a b h
  have hd := congrArg (codec.decOp? s) h
  rw [codec.dec_encOp, codec.dec_encOp] at hd
  exact Option.some.inj hd

mutual

theorem encodeCoreTerm_injective :
    ∀ {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : Term S Γ s},
      encodeCoreTerm codec t₁ = encodeCoreTerm codec t₂ → t₁ = t₂
  | _, _, .var v₁, .var v₂, h => by
      simp only [encodeCoreTerm, Preterm.app.injEq, true_and] at h
      exact congrArg Term.var (varToNat_injective (encodeEqNat_injective h))
  | _, _, .var _, .op _ _, h | _, _, .op _ _, .var _, h => by
      simp [encodeCoreTerm, Preterm.applyArgs] at h
  | _, _, .op op₁ args₁, .op op₂ args₂, h => by
      simp only [encodeCoreTerm, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      obtain ⟨hop, hargs⟩ := h
      obtain rfl := encOp_injective codec (encodeEqNat_injective hop)
      exact congrArg (Term.op op₁) (encodeCoreArgs_injective hargs)

theorem encodeCoreArgs_injective :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {a₁ a₂ : Args S as Γ},
      encodeCoreArgs codec a₁ = encodeCoreArgs codec a₂ → a₁ = a₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons h₁ t₁, .cons h₂ t₂, h => by
      simp only [encodeCoreArgs, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      exact congr (congrArg Args.cons (encodeCoreTerm_injective h.1))
        (encodeCoreArgs_injective h.2)

end

mutual

theorem encodeHypLayoutTerm_injective {T : LayoutTable S} :
    ∀ {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : LayoutTerm T Γ s},
      encodeHypLayoutTerm codec t₁ = encodeHypLayoutTerm codec t₂ → t₁ = t₂
  | _, _, .var v₁, .var v₂, h => by
      simp only [encodeHypLayoutTerm, Preterm.app.injEq, true_and] at h
      exact congrArg LayoutTerm.var (varToNat_injective (encodeEqNat_injective h))
  | _, _, .var _, .app _ _ _, h | _, _, .app _ _ _, .var _, h => by
      simp [encodeHypLayoutTerm, Preterm.applyArgs] at h
  | _, _, .app op₁ n₁ a₁, .app op₂ n₂ a₂, h => by
      simp only [encodeHypLayoutTerm, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      obtain ⟨⟨hop, hnames⟩, hargs⟩ := h
      obtain rfl := encOp_injective codec (encodeEqNat_injective hop)
      obtain rfl := namesToNatList_injective (encodeEqNatList_injective hnames)
      exact congrArg (LayoutTerm.app op₁ n₁) (encodeHypLayoutArgs_injective hargs)

theorem encodeHypLayoutArgs_injective {T : LayoutTable S} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {a₁ a₂ : LayoutArgs T as Γ},
      encodeHypLayoutArgs codec a₁ = encodeHypLayoutArgs codec a₂ → a₁ = a₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons h₁ t₁, .cons h₂ t₂, h => by
      simp only [encodeHypLayoutArgs, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      exact congr (congrArg LayoutArgs.cons (encodeHypLayoutTerm_injective h.1))
        (encodeHypLayoutArgs_injective h.2)

end

mutual

theorem encodeLayoutTerm_injective {T : LayoutTable S} :
    ∀ {Γ : Ctx S} {s : S.Srt} {t₁ t₂ : LayoutTerm T Γ s},
      encodeLayoutTerm codec t₁ = encodeLayoutTerm codec t₂ → t₁ = t₂
  | _, _, .var v₁, .var v₂, h => by
      simp only [encodeLayoutTerm, Preterm.app.injEq, true_and] at h
      exact congrArg LayoutTerm.var (varToNat_injective (encodeEqNat_injective h))
  | _, _, .var _, .app _ _ _, h | _, _, .app _ _ _, .var _, h => by
      simp [encodeLayoutTerm, Preterm.applyArgs] at h
  | _, _, .app op₁ n₁ a₁, .app op₂ n₂ a₂, h => by
      simp only [encodeLayoutTerm, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      obtain ⟨⟨hop, hnames⟩, hargs⟩ := h
      obtain rfl := encOp_injective codec (encodeEqNat_injective hop)
      obtain rfl := namesToNatList_injective (encodeEqNatList_injective hnames)
      exact congrArg (LayoutTerm.app op₁ n₁) (encodeLayoutArgs_injective hargs)

theorem encodeLayoutArgs_injective {T : LayoutTable S} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {a₁ a₂ : LayoutArgs T as Γ},
      encodeLayoutArgs codec a₁ = encodeLayoutArgs codec a₂ → a₁ = a₂
  | _, _, .nil, .nil, _ => rfl
  | _, _, .cons h₁ t₁, .cons h₂ t₂, h => by
      simp only [encodeLayoutArgs, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
      exact congr (congrArg LayoutArgs.cons (encodeLayoutTerm_injective h.1))
        (encodeLayoutArgs_injective h.2)

end

theorem encodeScopedSort_injective : Function.Injective (encodeScopedSort codec) := by
  rintro ⟨Γ₁, s₁⟩ ⟨Γ₂, s₂⟩ h
  simp only [encodeScopedSort, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
  have hctx : Γ₁ = Γ₂ :=
    List.map_injective_iff.mpr (encSrt_injective codec) (encodeEqNatList_injective h.1)
  have hsrt : s₁ = s₂ := encSrt_injective codec (encodeEqNat_injective h.2)
  cases hctx; cases hsrt; rfl

theorem encodeScopedEqClaim_injective {T : LayoutTable S} :
    Function.Injective (encodeScopedEqClaim codec (T := T)) := by
  rintro ⟨p₁, l₁, r₁⟩ ⟨p₂, l₂, r₂⟩ h
  simp only [encodeScopedEqClaim, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
  obtain ⟨⟨hp, hl⟩, hr⟩ := h
  obtain rfl := encodeScopedSort_injective codec hp
  obtain rfl := encodeHypLayoutTerm_injective codec hl
  obtain rfl := encodeHypLayoutTerm_injective codec hr
  rfl

theorem encodeClaimList_injective {T : LayoutTable S} :
    Function.Injective (encodeClaimList codec (T := T)) := by
  intro cs₁
  induction cs₁ with
  | nil =>
      intro cs₂ h
      cases cs₂ with
      | nil => rfl
      | cons _ _ => simp [encodeClaimList, Preterm.applyArgs] at h
  | cons c₁ cs₁ ih =>
      intro cs₂ h
      cases cs₂ with
      | nil => simp [encodeClaimList, Preterm.applyArgs] at h
      | cons c₂ cs₂ =>
          simp only [encodeClaimList, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
          rw [encodeScopedEqClaim_injective codec h.1, ih h.2]

end DecInjective

end Lowering

/-! ### Conversion normalizer `normEqPreterm` (soundness of `eqDefinitions`) -/

/-- Normalize every saturated `eqNamedApp op names args` to `eqCoreApp op args`,
dropping surface binder spellings while preserving every other constructor identically. -/
def normEqPreterm : Preterm → Preterm
  | .var i => .var i
  | .term i => .term i
  | .app (.app (.app (.term 7) op) _names) args =>
      .app (.app (.term 6) (normEqPreterm op)) (normEqPreterm args)
  | .app f a => .app (normEqPreterm f) (normEqPreterm a)

theorem normEqPreterm_app_not7 {f a : Preterm}
    (h : ∀ op nm, f ≠ .app (.app (.term 7) op) nm) :
    normEqPreterm (.app f a) = .app (normEqPreterm f) (normEqPreterm a) := by
  cases f with
  | var _ => rfl
  | term _ => rfl
  | app f₁ f₂ =>
      cases f₁ with
      | var _ => rfl
      | term _ => rfl
      | app f₁₁ f₁₂ =>
          cases f₁₁ with
          | var _ => rfl
          | app _ _ => rfl
          | term k =>
              cases k with
              | zero => rfl
              | succ k' =>
                  match k' with
                  | 6 => exact False.elim (h f₁₂ f₂ rfl)
                  | 0 | 1 | 2 | 3 | 4 | 5 | _ + 7 => rfl

private theorem applyArgs_term_ne_seven2 {sym : Nat} (hne : sym ≠ 7) :
    ∀ (xs : List Preterm) (op nm : Preterm),
      Preterm.applyArgs (.term sym) xs ≠ .app (.app (.term 7) op) nm
  | [], _, _, h => by cases h
  | [_], _, _, h => by cases h
  | [_, _], _, _, h => by
      simp only [Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq] at h
      exact hne h.1.1
  | a :: b :: c :: rest, op, nm, h => by
      have hne1 : ∀ (g : Preterm) (ys : List Preterm) (k : Nat) (x y : Preterm),
          g ≠ .term k →
          (∀ u, g ≠ .app (.term k) u) →
          (∀ u v, g ≠ .app (.app (.term k) u) v) →
          Preterm.applyArgs g ys ≠ .app (.app (.term k) x) y := by
        intro g ys
        induction ys generalizing g with
        | nil => intro k x y _ _ h2 hEq; exact h2 x y hEq
        | cons z zs ih =>
            intro k x y h0 h1 h2 hEq
            exact ih (.app g z) k x y (fun h => by cases h)
              (fun u hu => by cases hu; exact h0 rfl)
              (fun u v hv => by cases hv; exact h1 u rfl) hEq
      have hhead : Preterm.applyArgs (.term sym) (a :: b :: c :: rest) =
          Preterm.applyArgs (.app (.app (.app (.term sym) a) b) c) rest := rfl
      rw [hhead] at h
      exact hne1 _ rest 7 op nm (fun h => by cases h) (fun _ hu => by cases hu) (fun _ _ hv => by cases hv) h

theorem normEqPreterm_applyArgs_ne7 {sym : Nat} (hne : sym ≠ 7) (args : List Preterm) :
    normEqPreterm (Preterm.applyArgs (.term sym) args) =
      Preterm.applyArgs (.term sym) (args.map normEqPreterm) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [Preterm.applyArgs_append, List.map_append, Preterm.applyArgs_append]
      simp only [Preterm.applyArgs, List.map_singleton]
      rw [normEqPreterm_app_not7 (applyArgs_term_ne_seven2 hne xs), ih]

/-- Every MM0 typed conversion under `eqDefinitions` preserves `normEqPreterm`. -/
theorem normEqPreterm_of_converts {ctx : Context} {l r : Preterm} {sort : Nat}
    (h : Converts eqTermSignature eqDefinitions ctx l r sort) :
    normEqPreterm l = normEqPreterm r := by
  induction h using Converts.rec
      (motive_2 := fun ls rs _ _ => ls.map normEqPreterm = rs.map normEqPreterm) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | @congruence sym decl ls rs hsig hargs ih =>
      by_cases h7 : sym = 7
      · subst h7
        have hdecl : decl = mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort :=
          Option.some.inj hsig.symm
        subst hdecl
        cases hargs with
        | cons _ _ _ hargs1 =>
            cases hargs1 with
            | cons _ _ _ hargs2 =>
                cases hargs2 with
                | cons _ _ _ hargs3 =>
                    cases hargs3
                    simp only [List.map_cons, List.cons.injEq] at ih
                    simp only [Preterm.applyArgs, normEqPreterm, ih.1, ih.2.2.1]
      · rw [normEqPreterm_applyArgs_ne7 h7 ls, normEqPreterm_applyArgs_ne7 h7 rs, ih]
  | @unfold sym decl args images res hsig hunf _ =>
      cases hunf with
      | @intro _ body _ hsig' hdef hfits _ hsub =>
          cases sym with
          | zero => simp [eqDefinitions] at hdef
          | succ sym' =>
              match sym' with
              | 6 =>
                  simp only [eqDefinitions, Option.some.injEq] at hdef
                  subst hdef
                  obtain rfl := Option.some.inj (hsig.symm.trans hsig')
                  have hdecl : decl = mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort :=
                    Option.some.inj hsig.symm
                  subst hdecl
                  cases hfits with
                  | @cons a0 _ _ _ _ hfits1 =>
                      cases hfits1 with
                      | @cons a1 _ _ _ _ hfits2 =>
                          cases hfits2 with
                          | @cons a2 _ _ _ _ hfits3 =>
                              cases hfits3
                              have hres : res = Preterm.applyArgs (.term eqSymCoreApp) [a0, a2] := by
                                cases hsub with
                                | app hf ha =>
                                    cases hf with
                                    | app ht hv0 =>
                                        cases ht
                                        cases hv0 with
                                        | var hv0 =>
                                            cases ha with
                                            | var hv2 =>
                                                simp [Definition.substitutionValues, Substitution.ofList] at hv0 hv2
                                                subst hv0; subst hv2; rfl
                              subst hres
                              rfl
              | 0 | 1 | 2 | 3 | 4 | 5 | _ + 7 => simp [eqDefinitions] at hdef
  | nil => rfl
  | cons _ _ _ _ ih₁ ih₂ => simp [ih₁, ih₂]

theorem normEqPreterm_encodeEqNat (n : Nat) : normEqPreterm (encodeEqNat n) = encodeEqNat n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => rw [encodeEqNat]; rfl
      | succ m =>
          rw [encodeEqNat]
          by_cases hodd : (m + 1) % 2 = 1
          · simp only [hodd, ↓reduceIte, normEqPreterm, ih (m / 2) (by omega)]
          · simp only [hodd, ↓reduceIte, normEqPreterm, ih ((m - 1) / 2) (by omega)]

theorem normEqPreterm_encodeEqNatList (xs : List Nat) :
    normEqPreterm (encodeEqNatList xs) = encodeEqNatList xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [encodeEqNatList, Preterm.applyArgs, normEqPreterm, normEqPreterm_encodeEqNat, ih]

section NormEqImages

variable {S : Mettapedia.OSLF.Binding.Signature} (codec : BindingCodec S)

mutual

theorem normEqPreterm_encodeLayoutTerm {T : LayoutTable S} :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      normEqPreterm (encodeLayoutTerm codec t) = encodeCoreTerm codec t.eraseLayout
  | _, _, .var v => by
      simp [encodeLayoutTerm, encodeCoreTerm, LayoutTerm.eraseLayout, normEqPreterm,
        normEqPreterm_encodeEqNat]
  | _, _, .app op names args => by
      simp [encodeLayoutTerm, encodeCoreTerm, LayoutTerm.eraseLayout, Preterm.applyArgs,
        normEqPreterm, normEqPreterm_encodeEqNat, normEqPreterm_encodeLayoutArgs args]

theorem normEqPreterm_encodeLayoutArgs {T : LayoutTable S} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      normEqPreterm (encodeLayoutArgs codec args) = encodeCoreArgs codec args.eraseLayout
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      simp [encodeLayoutArgs, encodeCoreArgs, LayoutArgs.eraseLayout, Preterm.applyArgs,
        normEqPreterm, normEqPreterm_encodeLayoutTerm hd, normEqPreterm_encodeLayoutArgs tl]

end

mutual

theorem normEqPreterm_encodeHypLayoutTerm {T : LayoutTable S} :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      normEqPreterm (encodeHypLayoutTerm codec t) = encodeHypLayoutTerm codec t
  | _, _, .var v => by simp [encodeHypLayoutTerm, normEqPreterm, normEqPreterm_encodeEqNat]
  | _, _, .app op names args => by
      simp [encodeHypLayoutTerm, Preterm.applyArgs, normEqPreterm,
        normEqPreterm_encodeEqNat, normEqPreterm_encodeEqNatList,
        normEqPreterm_encodeHypLayoutArgs args]

theorem normEqPreterm_encodeHypLayoutArgs {T : LayoutTable S} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      normEqPreterm (encodeHypLayoutArgs codec args) = encodeHypLayoutArgs codec args
  | _, _, .nil => rfl
  | _, _, .cons hd tl => by
      simp [encodeHypLayoutArgs, Preterm.applyArgs, normEqPreterm,
        normEqPreterm_encodeHypLayoutTerm hd, normEqPreterm_encodeHypLayoutArgs tl]

end

theorem normEqPreterm_encodeScopedSort (p : ScopedSort S) :
    normEqPreterm (encodeScopedSort codec p) = encodeScopedSort codec p := by
  simp [encodeScopedSort, Preterm.applyArgs, normEqPreterm,
    normEqPreterm_encodeEqNatList, normEqPreterm_encodeEqNat]

theorem normEqPreterm_encodeScopedEqClaim {T : LayoutTable S} (c : ScopedEqClaim T) :
    normEqPreterm (encodeScopedEqClaim codec c) = encodeScopedEqClaim codec c := by
  simp [encodeScopedEqClaim, Preterm.applyArgs, normEqPreterm,
    normEqPreterm_encodeScopedSort, normEqPreterm_encodeHypLayoutTerm]

theorem normEqPreterm_encodeClaimList {T : LayoutTable S} (cs : List (ScopedEqClaim T)) :
    normEqPreterm (encodeClaimList codec cs) = encodeClaimList codec cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp [encodeClaimList, Preterm.applyArgs, normEqPreterm,
        normEqPreterm_encodeScopedEqClaim, ih]

theorem normEqPreterm_encodeHypScopedEq {T : LayoutTable S} (j : HypScopedEq T) :
    normEqPreterm (encodeHypScopedEq codec j) =
      Preterm.applyArgs (.term eqSymSeq)
        [encodeClaimList codec j.hyps, encodeScopedSort codec j.claim.scope,
          encodeCoreTerm codec j.claim.lhs.eraseLayout,
          encodeCoreTerm codec j.claim.rhs.eraseLayout] := by
  simp [encodeHypScopedEq, Preterm.applyArgs, normEqPreterm,
    normEqPreterm_encodeClaimList, normEqPreterm_encodeScopedSort,
    normEqPreterm_encodeLayoutTerm]

theorem normEqPreterm_encodeHypScopedEq_inv {T : LayoutTable S}
    {j₁ j₂ : HypScopedEq T}
    (h : normEqPreterm (encodeHypScopedEq codec j₁) = normEqPreterm (encodeHypScopedEq codec j₂)) :
    j₁.hyps = j₂.hyps ∧
    ∃ (hs : j₁.claim.scope = j₂.claim.scope),
      (hs ▸ j₁.claim.lhs : LayoutTerm T j₂.claim.scope.1 j₂.claim.scope.2).eraseLayout =
        j₂.claim.lhs.eraseLayout ∧
      (hs ▸ j₁.claim.rhs : LayoutTerm T j₂.claim.scope.1 j₂.claim.scope.2).eraseLayout =
        j₂.claim.rhs.eraseLayout := by
  rcases j₁ with ⟨h₁, ⟨p₁, l₁, r₁⟩⟩
  rcases j₂ with ⟨h₂, ⟨p₂, l₂, r₂⟩⟩
  rw [normEqPreterm_encodeHypScopedEq, normEqPreterm_encodeHypScopedEq] at h
  simp only [Preterm.applyArgs, Preterm.app.injEq, true_and] at h
  obtain ⟨⟨⟨hh, hp⟩, hl⟩, hr⟩ := h
  obtain rfl := encodeClaimList_injective codec hh
  obtain rfl := encodeScopedSort_injective codec hp
  exact ⟨rfl, rfl, encodeCoreTerm_injective codec hl, encodeCoreTerm_injective codec hr⟩

theorem encodeHypScopedEq_injective {T : LayoutTable S} :
    Function.Injective (encodeHypScopedEq codec (T := T)) := by
  rintro ⟨h₁, ⟨p₁, l₁, r₁⟩⟩ ⟨h₂, ⟨p₂, l₂, r₂⟩⟩ h
  simp only [encodeHypScopedEq, Preterm.applyArgs, Preterm.app.injEq, true_and] at h
  obtain ⟨⟨⟨hh, hp⟩, hl⟩, hr⟩ := h
  obtain rfl := encodeClaimList_injective codec hh
  obtain rfl := encodeScopedSort_injective codec hp
  obtain rfl := encodeLayoutTerm_injective codec hl
  obtain rfl := encodeLayoutTerm_injective codec hr
  rfl

theorem normEqPreterm_encodeHypScopedEq_hyps {T : LayoutTable S} {j₁ j₂ : HypScopedEq T}
    (h : normEqPreterm (encodeHypScopedEq codec j₁) = normEqPreterm (encodeHypScopedEq codec j₂)) :
    j₁.hyps = j₂.hyps :=
  (normEqPreterm_encodeHypScopedEq_inv codec h).1

theorem normEqPreterm_encodeHypScopedEq_scope {T : LayoutTable S} {j₁ j₂ : HypScopedEq T}
    (h : normEqPreterm (encodeHypScopedEq codec j₁) = normEqPreterm (encodeHypScopedEq codec j₂)) :
    j₁.claim.scope = j₂.claim.scope :=
  (normEqPreterm_encodeHypScopedEq_inv codec h).2.choose

theorem normEqPreterm_encodeHypScopedEq_terms {T : LayoutTable S}
    {hyps : List (ScopedEqClaim T)} {p : ScopedSort S} {l₁ r₁ l₂ r₂ : LayoutTerm T p.1 p.2}
    (h : normEqPreterm (encodeHypScopedEq codec ⟨hyps, ⟨p, l₁, r₁⟩⟩) =
      normEqPreterm (encodeHypScopedEq codec ⟨hyps, ⟨p, l₂, r₂⟩⟩)) :
    l₁.eraseLayout = l₂.eraseLayout ∧ r₁.eraseLayout = r₂.eraseLayout := by
  obtain ⟨_, hs, hl, hr⟩ := normEqPreterm_encodeHypScopedEq_inv codec h
  exact ⟨hl, hr⟩

end NormEqImages

/-! ### Type-valued `ScopedEqDerivation` and constructive alpha-transport -/

section ScopedEqDerivations

variable {S : Mettapedia.OSLF.Binding.Signature} {T : LayoutTable S}

mutual

/-- Type-valued derivation tree for `GSLTProofs.ScopedEqRule T baseEq`. -/
inductive ScopedEqDerivation (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) :
    HypScopedEq T → Type where
  | hypRef {hyps : List (ScopedEqClaim T)} {index : Nat} {c : ScopedEqClaim T}
      (h : hyps[index]? = some c) :
      ScopedEqDerivation T baseEq ⟨hyps, c⟩
  | axiomStep {hyps : List (ScopedEqClaim T)} {index : Nat} {c : ScopedEqClaim T}
      (h : baseEq[index]? = some c) :
      ScopedEqDerivation T baseEq ⟨hyps, c⟩
  | refl (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (t : LayoutTerm T Γ s) :
      ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), t, t⟩⟩
  | symm {hyps : List (ScopedEqClaim T)} {Γ : Ctx S} {s : S.Srt}
      {a b : LayoutTerm T Γ s}
      (d : ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), a, b⟩⟩) :
      ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), b, a⟩⟩
  | trans {hyps : List (ScopedEqClaim T)} {Γ : Ctx S} {s : S.Srt}
      {a b c : LayoutTerm T Γ s}
      (d₁ : ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), a, b⟩⟩)
      (d₂ : ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), b, c⟩⟩) :
      ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), a, c⟩⟩
  | congr (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (op : S.Op s) (names : Names (T.layout op).slots)
      {argsL argsR : LayoutArgs T (S.arity op) Γ}
      (children : ScopedEqArgsDerivation T baseEq hyps argsL argsR) :
      ScopedEqDerivation T baseEq
        ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩
  | hypCut {hyps : List (ScopedEqClaim T)} {extra target : ScopedEqClaim T}
      (d₁ : ScopedEqDerivation T baseEq ⟨hyps, extra⟩)
      (d₂ : ScopedEqDerivation T baseEq ⟨extra :: hyps, target⟩) :
      ScopedEqDerivation T baseEq ⟨hyps, target⟩
  | alpha (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
      (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
      (args : LayoutArgs T (S.arity op) Γ) :
      ScopedEqDerivation T baseEq
        ⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesR args⟩⟩

inductive ScopedEqArgsDerivation (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) :
    List (ScopedEqClaim T) → {as : List (MetaArity S)} → {Γ : Ctx S} →
    LayoutArgs T as Γ → LayoutArgs T as Γ → Type where
  | nil {hyps : List (ScopedEqClaim T)} {Γ : Ctx S} :
      ScopedEqArgsDerivation T baseEq hyps (.nil : LayoutArgs T [] Γ) .nil
  | cons {hyps : List (ScopedEqClaim T)} {bs : List S.Srt} {s : S.Srt}
      {as : List (MetaArity S)} {Γ : Ctx S}
      {hdL hdR : LayoutTerm T (bs ++ Γ) s}
      {tlL tlR : LayoutArgs T as Γ}
      (hd : ScopedEqDerivation T baseEq ⟨hyps, ⟨(bs ++ Γ, s), hdL, hdR⟩⟩)
      (tl : ScopedEqArgsDerivation T baseEq hyps tlL tlR) :
      ScopedEqArgsDerivation T baseEq hyps (.cons hdL tlL) (.cons hdR tlR)

end

mutual

theorem scopedEqDerivation_sound {baseEq : List (ScopedEqClaim T)} :
    ∀ {j : HypScopedEq T}, ScopedEqDerivation T baseEq j → Derives (ScopedEqRule T baseEq) j
  | _, .hypRef h => .node [] _ (.hypRef h) (fun _ m => by cases m)
  | _, .axiomStep h => .node [] _ (.axiomStep h) (fun _ m => by cases m)
  | _, .refl hyps t => .node [] _ (.refl hyps t) (fun _ m => by cases m)
  | _, .symm d =>
      .node [_] _ (.symm _ _ _) fun p mp => by
        rcases List.mem_singleton.mp mp with rfl
        exact scopedEqDerivation_sound d
  | _, .trans d₁ d₂ =>
      .node [_, _] _ (.trans _ _ _ _) fun p mp => by
        rcases List.mem_cons.mp mp with rfl | mp'
        · exact scopedEqDerivation_sound d₁
        · rcases List.mem_singleton.mp mp' with rfl
          exact scopedEqDerivation_sound d₂
  | _, .congr hyps op names children =>
      .node _ _ (.congr hyps op names _ _) (scopedEqArgsDerivation_sound children)
  | _, .hypCut d₁ d₂ =>
      .node [_, _] _ (.hypCut _ _ _) fun p mp => by
        rcases List.mem_cons.mp mp with rfl | mp'
        · exact scopedEqDerivation_sound d₁
        · rcases List.mem_singleton.mp mp' with rfl
          exact scopedEqDerivation_sound d₂
  | _, .alpha hyps op namesL namesR args =>
      .node [] _ (.alpha hyps op namesL namesR args) (fun _ m => by cases m)

theorem scopedEqArgsDerivation_sound {baseEq : List (ScopedEqClaim T)}
    {hyps : List (ScopedEqClaim T)} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} {argsL argsR : LayoutArgs T as Γ},
      ScopedEqArgsDerivation T baseEq hyps argsL argsR →
      ∀ p ∈ eqPremises hyps argsL argsR, Derives (ScopedEqRule T baseEq) p
  | _, _, .nil, .nil, .nil, _, m => by cases m
  | _, _, .cons _ _, .cons _ _, .cons hd tl, p, m => by
      rcases List.mem_cons.mp m with rfl | m'
      · exact scopedEqDerivation_sound hd
      · exact scopedEqArgsDerivation_sound tl p m'

end

private theorem nonempty_argsDerivation_of_all {baseEq : List (ScopedEqClaim T)}
    {hyps : List (ScopedEqClaim T)} :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (argsL argsR : LayoutArgs T as Γ),
      (∀ p ∈ eqPremises hyps argsL argsR, Nonempty (ScopedEqDerivation T baseEq p)) →
      Nonempty (ScopedEqArgsDerivation T baseEq hyps argsL argsR)
  | [], _, .nil, .nil, _ => ⟨.nil⟩
  | _ :: _, _, .cons _ tlL, .cons _ tlR, h => by
      obtain ⟨hd⟩ := h _ List.mem_cons_self
      obtain ⟨tl⟩ := nonempty_argsDerivation_of_all tlL tlR (fun p mp => h p (List.mem_cons_of_mem _ mp))
      exact ⟨.cons hd tl⟩

theorem derives_scopedEq_iff_nonempty {baseEq : List (ScopedEqClaim T)} (j : HypScopedEq T) :
    Derives (ScopedEqRule T baseEq) j ↔ Nonempty (ScopedEqDerivation T baseEq j) := by
  constructor
  · intro h
    refine Derives.least (fun x => Nonempty (ScopedEqDerivation T baseEq x)) ?_ h
    intro ps c rule ih
    cases rule with
    | hypRef hget => exact ⟨.hypRef hget⟩
    | axiomStep hget => exact ⟨.axiomStep hget⟩
    | refl hyps t => exact ⟨.refl hyps t⟩
    | symm _ _ _ =>
        obtain ⟨d⟩ := ih _ List.mem_cons_self
        exact ⟨.symm d⟩
    | trans _ _ _ _ =>
        obtain ⟨d₁⟩ := ih _ List.mem_cons_self
        obtain ⟨d₂⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨.trans d₁ d₂⟩
    | congr hyps op names argsL argsR =>
        obtain ⟨ds⟩ := nonempty_argsDerivation_of_all argsL argsR ih
        exact ⟨.congr hyps op names ds⟩
    | hypCut _ _ _ =>
        obtain ⟨d₁⟩ := ih _ List.mem_cons_self
        obtain ⟨d₂⟩ := ih _ (List.mem_cons_of_mem _ List.mem_cons_self)
        exact ⟨.hypCut d₁ d₂⟩
    | alpha hyps op namesL namesR args => exact ⟨.alpha hyps op namesL namesR args⟩
  · rintro ⟨d⟩
    exact scopedEqDerivation_sound d

mutual

/-- Constructive alpha-equivalence bridge: any two `LayoutTerm`s with equal nameless core
(`t₁.eraseLayout = t₂.eraseLayout`) have a constructive `ScopedEqDerivation` built from
`.refl`, `.congr`, `.alpha`, and `.trans`. -/
def alphaBridge (baseEq : List (ScopedEqClaim T)) (hyps : List (ScopedEqClaim T)) :
    {Γ : Ctx S} → {s : S.Srt} → (t₁ t₂ : LayoutTerm T Γ s) →
    t₁.eraseLayout = t₂.eraseLayout →
    ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), t₁, t₂⟩⟩
  | _, _, .var v₁, .var v₂, h => by
      have hv : v₁ = v₂ := by simpa [LayoutTerm.eraseLayout] using h
      subst hv
      exact .refl hyps (.var v₁)
  | _, _, .var _, .app _ _ _, h => False.elim (by simp [LayoutTerm.eraseLayout] at h)
  | _, _, .app _ _ _, .var _, h => False.elim (by simp [LayoutTerm.eraseLayout] at h)
  | _, _, .app op₁ names₁ args₁, .app op₂ names₂ args₂, h => by
      simp only [LayoutTerm.eraseLayout, Term.op.injEq] at h
      obtain ⟨rfl, hargs⟩ := h
      have hargsEq : args₁.eraseLayout = args₂.eraseLayout := eq_of_heq hargs
      exact .trans
        (.congr hyps op₁ names₁ (alphaBridgeArgs baseEq hyps args₁ args₂ hargsEq))
        (.alpha hyps op₁ names₁ names₂ args₂)

def alphaBridgeArgs (baseEq : List (ScopedEqClaim T)) (hyps : List (ScopedEqClaim T)) :
    {as : List (MetaArity S)} → {Γ : Ctx S} →
    (a₁ a₂ : LayoutArgs T as Γ) → a₁.eraseLayout = a₂.eraseLayout →
    ScopedEqArgsDerivation T baseEq hyps a₁ a₂
  | _, _, .nil, .nil, _ => .nil
  | _, _, .cons h₁ t₁, .cons h₂ t₂, h => by
      simp only [LayoutArgs.eraseLayout, Args.cons.injEq] at h
      exact .cons (alphaBridge baseEq hyps h₁ h₂ h.1) (alphaBridgeArgs baseEq hyps t₁ t₂ h.2)

end

/-- Transport any `ScopedEqDerivation` across equal nameless cores on both sides. -/
def transportEraseEq {baseEq : List (ScopedEqClaim T)} {hyps : List (ScopedEqClaim T)}
    {Γ : Ctx S} {s : S.Srt} {l₁ r₁ l₂ r₂ : LayoutTerm T Γ s}
    (d : ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), l₁, r₁⟩⟩)
    (hl : l₁.eraseLayout = l₂.eraseLayout) (hr : r₁.eraseLayout = r₂.eraseLayout) :
    ScopedEqDerivation T baseEq ⟨hyps, ⟨(Γ, s), l₂, r₂⟩⟩ :=
  .trans (.trans (alphaBridge baseEq hyps l₂ l₁ hl.symm) d) (alphaBridge baseEq hyps r₁ r₂ hr)

end ScopedEqDerivations

/-! ### Canonical `Nat` coding of structural (non-`alpha`) equality rule instances -/

section EqRuleTable

variable {S : Mettapedia.OSLF.Binding.Signature} [DecidableEq S.Srt]
variable (codec : BindingCodec S) {T : LayoutTable S}

def encCtxNat (Γ : Ctx S) : Nat := encListNat (Γ.map codec.encSrt)

def decCtxNat? (n : Nat) : Option (Ctx S) := (decListNat n).mapM codec.decSrt?

omit [DecidableEq S.Srt] in
theorem decCtxNat?_encCtxNat (Γ : Ctx S) : decCtxNat? codec (encCtxNat codec Γ) = some Γ := by
  unfold decCtxNat? encCtxNat
  rw [decListNat_encListNat]
  induction Γ with
  | nil => rfl
  | cons s Γ ih => simp [codec.dec_encSrt, ih]

mutual

def encLayoutTermNat : {Γ : Ctx S} → {s : S.Srt} → LayoutTerm T Γ s → Nat
  | _, _, .var v => Nat.pair 0 (varToNat v) + 1
  | _, _, .app op names args =>
      Nat.pair 1 (Nat.pair (codec.encOp op)
        (Nat.pair (encListNat (namesToNatList names)) (encLayoutArgsNat args))) + 1

def encLayoutArgsNat : {as : List (MetaArity S)} → {Γ : Ctx S} → LayoutArgs T as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons hd tl => Nat.pair (encLayoutTermNat hd) (encLayoutArgsNat tl) + 1

end

mutual

def decLayoutTermNat? (T : LayoutTable S) :
    (Γ : Ctx S) → (s : S.Srt) → Nat → Option (LayoutTerm T Γ s)
  | _, _, 0 => none
  | Γ, s, n + 1 =>
      match (Nat.unpair n).1 with
      | 0 => (varOfNat? Γ s (Nat.unpair n).2).map .var
      | 1 => do
          let op ← codec.decOp? s (Nat.unpair (Nat.unpair n).2).1
          let names ← namesOfNatList? (T.layout op).slots
            (decListNat (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).1)
          let args ← decLayoutArgsNat? T (S.arity op) Γ
            (Nat.unpair (Nat.unpair (Nat.unpair n).2).2).2
          pure (.app op names args)
      | _ => none
termination_by _ _ n => n
decreasing_by
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _)
    (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _)))

def decLayoutArgsNat? (T : LayoutTable S) :
    (as : List (MetaArity S)) → (Γ : Ctx S) → Nat → Option (LayoutArgs T as Γ)
  | [], _, 0 => some .nil
  | (bs, s) :: as, Γ, n + 1 => do
      let hd ← decLayoutTermNat? T (bs ++ Γ) s (Nat.unpair n).1
      let tl ← decLayoutArgsNat? T as Γ (Nat.unpair n).2
      pure (.cons hd tl)
  | _, _, _ => none
termination_by _ _ n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.unpair_left_le n)
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le n)

end

mutual

theorem decLayoutTermNat?_enc :
    ∀ {Γ : Ctx S} {s : S.Srt} (t : LayoutTerm T Γ s),
      decLayoutTermNat? codec T Γ s (encLayoutTermNat codec t) = some t
  | Γ, s, .var v => by
      rw [encLayoutTermNat, decLayoutTermNat?]
      simp [Nat.unpair_pair, varOfNat?_varToNat]
  | Γ, s, .app op names args => by
      rw [encLayoutTermNat, decLayoutTermNat?]
      simp [Nat.unpair_pair, codec.dec_encOp, decListNat_encListNat,
        namesOfNatList?_namesToNatList, decLayoutArgsNat?_enc args]

theorem decLayoutArgsNat?_enc :
    ∀ {as : List (MetaArity S)} {Γ : Ctx S} (args : LayoutArgs T as Γ),
      decLayoutArgsNat? codec T as Γ (encLayoutArgsNat codec args) = some args
  | [], _, .nil => by rw [encLayoutArgsNat, decLayoutArgsNat?]
  | _ :: _, _, .cons hd tl => by
      rw [encLayoutArgsNat, decLayoutArgsNat?]
      simp [Nat.unpair_pair, decLayoutTermNat?_enc hd, decLayoutArgsNat?_enc tl]

end

def encScopedEqClaimNat (c : ScopedEqClaim T) : Nat :=
  Nat.pair (Nat.pair (encCtxNat codec c.scope.1) (codec.encSrt c.scope.2))
    (Nat.pair (encLayoutTermNat codec c.lhs) (encLayoutTermNat codec c.rhs))

def decScopedEqClaimNat? (T : LayoutTable S) (n : Nat) : Option (ScopedEqClaim T) := do
  let p := Nat.unpair n
  let sp := Nat.unpair p.1
  let tp := Nat.unpair p.2
  let Γ ← decCtxNat? codec sp.1
  let s ← codec.decSrt? sp.2
  let lhs ← decLayoutTermNat? codec T Γ s tp.1
  let rhs ← decLayoutTermNat? codec T Γ s tp.2
  pure ⟨(Γ, s), lhs, rhs⟩

theorem decScopedEqClaimNat?_enc (c : ScopedEqClaim T) :
    decScopedEqClaimNat? codec T (encScopedEqClaimNat codec c) = some c := by
  rcases c with ⟨⟨Γ, s⟩, lhs, rhs⟩
  simp [encScopedEqClaimNat, decScopedEqClaimNat?, Nat.unpair_pair,
    decCtxNat?_encCtxNat, codec.dec_encSrt, decLayoutTermNat?_enc]

def encClaimListNat (cs : List (ScopedEqClaim T)) : Nat :=
  encListNat (cs.map (encScopedEqClaimNat codec))

def decClaimListNat? (T : LayoutTable S) (n : Nat) : Option (List (ScopedEqClaim T)) :=
  (decListNat n).mapM (decScopedEqClaimNat? codec T)

theorem decClaimListNat?_enc (cs : List (ScopedEqClaim T)) :
    decClaimListNat? codec T (encClaimListNat codec cs) = some cs := by
  unfold decClaimListNat? encClaimListNat
  rw [decListNat_encListNat]
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [decScopedEqClaimNat?_enc, ih]

/-- Discrete code for the 7 structural (non-`alpha`) equality rules of `ScopedEqRule`.
Notice `.alpha` is deliberately omitted: MM0 proves `.alpha` purely by `ConvWitness.unfold`
against `eqDefinitions`, never via an axiom. -/
inductive EqRuleCode (T : LayoutTable S) : Type where
  | hypRef (hyps : List (ScopedEqClaim T)) (index : Nat)
  | axiomStep (hyps : List (ScopedEqClaim T)) (index : Nat)
  | refl (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt) (t : LayoutTerm T Γ s)
  | symm (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt) (a b : LayoutTerm T Γ s)
  | trans (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt) (a b c : LayoutTerm T Γ s)
  | congr (hyps : List (ScopedEqClaim T)) (Γ : Ctx S) (s : S.Srt)
      (op : S.Op s) (names : Names (T.layout op).slots)
      (argsL argsR : LayoutArgs T (S.arity op) Γ)
  | hypCut (hyps : List (ScopedEqClaim T)) (extra target : ScopedEqClaim T)

def encEqRuleCode : EqRuleCode T → Nat
  | .hypRef hyps idx => Nat.pair 0 (Nat.pair (encClaimListNat codec hyps) idx)
  | .axiomStep hyps idx => Nat.pair 1 (Nat.pair (encClaimListNat codec hyps) idx)
  | .refl hyps Γ s t =>
      Nat.pair 2 (Nat.pair (encClaimListNat codec hyps)
        (Nat.pair (Nat.pair (encCtxNat codec Γ) (codec.encSrt s)) (encLayoutTermNat codec t)))
  | .symm hyps Γ s a b =>
      Nat.pair 3 (Nat.pair (encClaimListNat codec hyps)
        (Nat.pair (Nat.pair (encCtxNat codec Γ) (codec.encSrt s))
          (Nat.pair (encLayoutTermNat codec a) (encLayoutTermNat codec b))))
  | .trans hyps Γ s a b c =>
      Nat.pair 4 (Nat.pair (encClaimListNat codec hyps)
        (Nat.pair (Nat.pair (encCtxNat codec Γ) (codec.encSrt s))
          (Nat.pair (encLayoutTermNat codec a)
            (Nat.pair (encLayoutTermNat codec b) (encLayoutTermNat codec c)))))
  | .congr hyps Γ s op names argsL argsR =>
      Nat.pair 5 (Nat.pair (encClaimListNat codec hyps)
        (Nat.pair (Nat.pair (encCtxNat codec Γ) (codec.encSrt s))
          (Nat.pair (Nat.pair (codec.encOp op) (encListNat (namesToNatList names)))
            (Nat.pair (encLayoutArgsNat codec argsL) (encLayoutArgsNat codec argsR)))))
  | .hypCut hyps extra target =>
      Nat.pair 6 (Nat.pair (encClaimListNat codec hyps)
        (Nat.pair (encScopedEqClaimNat codec extra) (encScopedEqClaimNat codec target)))

def decEqRuleCode? (T : LayoutTable S) (n : Nat) : Option (EqRuleCode T) :=
  let top := Nat.unpair n
  let body := Nat.unpair top.2
  match top.1 with
  | 0 => (decClaimListNat? codec T body.1).map fun hyps => .hypRef hyps body.2
  | 1 => (decClaimListNat? codec T body.1).map fun hyps => .axiomStep hyps body.2
  | 2 => do
      let hyps ← decClaimListNat? codec T body.1
      let rest := Nat.unpair body.2
      let sp := Nat.unpair rest.1
      let Γ ← decCtxNat? codec sp.1
      let s ← codec.decSrt? sp.2
      let t ← decLayoutTermNat? codec T Γ s rest.2
      pure (.refl hyps Γ s t)
  | 3 => do
      let hyps ← decClaimListNat? codec T body.1
      let rest := Nat.unpair body.2
      let sp := Nat.unpair rest.1
      let ab := Nat.unpair rest.2
      let Γ ← decCtxNat? codec sp.1
      let s ← codec.decSrt? sp.2
      let a ← decLayoutTermNat? codec T Γ s ab.1
      let b ← decLayoutTermNat? codec T Γ s ab.2
      pure (.symm hyps Γ s a b)
  | 4 => do
      let hyps ← decClaimListNat? codec T body.1
      let rest := Nat.unpair body.2
      let sp := Nat.unpair rest.1
      let abc := Nat.unpair rest.2
      let bc := Nat.unpair abc.2
      let Γ ← decCtxNat? codec sp.1
      let s ← codec.decSrt? sp.2
      let a ← decLayoutTermNat? codec T Γ s abc.1
      let b ← decLayoutTermNat? codec T Γ s bc.1
      let c ← decLayoutTermNat? codec T Γ s bc.2
      pure (.trans hyps Γ s a b c)
  | 5 => do
      let hyps ← decClaimListNat? codec T body.1
      let rest := Nat.unpair body.2
      let sp := Nat.unpair rest.1
      let opArgs := Nat.unpair rest.2
      let opNm := Nat.unpair opArgs.1
      let lr := Nat.unpair opArgs.2
      let Γ ← decCtxNat? codec sp.1
      let s ← codec.decSrt? sp.2
      let op ← codec.decOp? s opNm.1
      let names ← namesOfNatList? (T.layout op).slots (decListNat opNm.2)
      let argsL ← decLayoutArgsNat? codec T (S.arity op) Γ lr.1
      let argsR ← decLayoutArgsNat? codec T (S.arity op) Γ lr.2
      pure (.congr hyps Γ s op names argsL argsR)
  | 6 => do
      let hyps ← decClaimListNat? codec T body.1
      let et := Nat.unpair body.2
      let extra ← decScopedEqClaimNat? codec T et.1
      let target ← decScopedEqClaimNat? codec T et.2
      pure (.hypCut hyps extra target)
  | _ => none

theorem decEqRuleCode?_enc (code : EqRuleCode T) :
    decEqRuleCode? codec T (encEqRuleCode codec code) = some code := by
  cases code with
  | hypRef hyps idx =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc]
  | axiomStep hyps idx =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc]
  | refl hyps Γ s t =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc,
        decCtxNat?_encCtxNat, codec.dec_encSrt, decLayoutTermNat?_enc]
  | symm hyps Γ s a b =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc,
        decCtxNat?_encCtxNat, codec.dec_encSrt, decLayoutTermNat?_enc]
  | trans hyps Γ s a b c =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc,
        decCtxNat?_encCtxNat, codec.dec_encSrt, decLayoutTermNat?_enc]
  | congr hyps Γ s op names argsL argsR =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc,
        decCtxNat?_encCtxNat, codec.dec_encSrt, codec.dec_encOp, decListNat_encListNat,
        namesOfNatList?_namesToNatList, decLayoutArgsNat?_enc]
  | hypCut hyps extra target =>
      simp [encEqRuleCode, decEqRuleCode?, Nat.unpair_pair, decClaimListNat?_enc,
        decScopedEqClaimNat?_enc]

/-- Premise and conclusion sequents of a structural equality rule code. -/
def EqRuleCode.instantiate? (baseEq : List (ScopedEqClaim T)) :
    EqRuleCode T → Option (List (HypScopedEq T) × HypScopedEq T)
  | .hypRef hyps idx => (hyps[idx]?).map fun c => ([], ⟨hyps, c⟩)
  | .axiomStep hyps idx => (baseEq[idx]?).map fun c => ([], ⟨hyps, c⟩)
  | .refl hyps Γ s t => some ([], ⟨hyps, ⟨(Γ, s), t, t⟩⟩)
  | .symm hyps Γ s a b => some ([⟨hyps, ⟨(Γ, s), a, b⟩⟩], ⟨hyps, ⟨(Γ, s), b, a⟩⟩)
  | .trans hyps Γ s a b c =>
      some ([⟨hyps, ⟨(Γ, s), a, b⟩⟩, ⟨hyps, ⟨(Γ, s), b, c⟩⟩], ⟨hyps, ⟨(Γ, s), a, c⟩⟩)
  | .congr hyps Γ s op names argsL argsR =>
      some (eqPremises hyps argsL argsR, ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩)
  | .hypCut hyps extra target =>
      some ([⟨hyps, extra⟩, ⟨extra :: hyps, target⟩], ⟨hyps, target⟩)

/-- Zero-`alpha`-axiom MM0 theorem signature for binder-scoped recorded equality. -/
def eqTheorems (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) : TheoremSignature := fun idx =>
  (decEqRuleCode? codec T idx).bind fun code =>
    (code.instantiate? baseEq).map fun pair =>
      ⟨[], pair.1.map (encodeHypScopedEq codec), encodeHypScopedEq codec pair.2⟩

/-- Full MM0 proof scope for binder-scoped recorded equality WITH `eqDefinitions` (`eqNamedApp := eqCoreApp`). -/
def eqScope (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) : BorrowedProofCursor.Scope where
  signature := eqTermSignature
  definitions := eqDefinitions
  theorems := eqTheorems codec T baseEq
  context := []
  hypotheses := []

/-- Definition-free comparison scope (`definitions = fun _ => none`), isolating the necessity
of `eqDefinitions` for `.alpha` conversion steps. -/
def eqScopeNoDefs (T : LayoutTable S) (baseEq : List (ScopedEqClaim T)) : BorrowedProofCursor.Scope where
  signature := eqTermSignature
  definitions := fun _ => none
  theorems := eqTheorems codec T baseEq
  context := []
  hypotheses := []

omit [DecidableEq S.Srt] in
theorem eqDecl_instantiates (ps : List (HypScopedEq T)) (c : HypScopedEq T) :
    TheoremDecl.Instantiates eqTermSignature []
      ⟨[], ps.map (encodeHypScopedEq codec), encodeHypScopedEq codec c⟩ []
      ⟨ps.map (encodeHypScopedEq codec), encodeHypScopedEq codec c⟩ where
  admissible := ⟨.nil, fun _ h => by cases h⟩
  hypotheses := by
    induction ps with
    | nil => exact .nil
    | cons p ps ih => exact .cons (encodeHypScopedEq_substitutes codec _ p) ih
  conclusion := encodeHypScopedEq_substitutes codec _ c

omit [DecidableEq S.Srt] in
theorem eqDecl_instantiates_inv {ps : List (HypScopedEq T)} {c : HypScopedEq T}
    {args : List Preterm} {inst : TheoremInstance}
    (h : TheoremDecl.Instantiates eqTermSignature []
      ⟨[], ps.map (encodeHypScopedEq codec), encodeHypScopedEq codec c⟩ args inst) :
    args = [] ∧ inst = ⟨ps.map (encodeHypScopedEq codec), encodeHypScopedEq codec c⟩ := by
  have hlen : args.length = 0 := h.admissible.length_eq
  cases args with
  | cons _ _ => simp at hlen
  | nil => exact ⟨rfl, h.deterministic (eqDecl_instantiates codec ps c)⟩

theorem eqTheorems_enc (baseEq : List (ScopedEqClaim T)) (code : EqRuleCode T) :
    eqTheorems codec T baseEq (encEqRuleCode codec code) =
      (code.instantiate? baseEq).map fun pair =>
        ⟨[], pair.1.map (encodeHypScopedEq codec), encodeHypScopedEq codec pair.2⟩ := by
  simp [eqTheorems, decEqRuleCode?_enc]

/-! ### Explicit MM0 `ConvWitness` for `.alpha` (real `unfold` + `symm` + `trans` + `congruence`) -/

/-- Explicit MM0 `ConvWitness` certifying `eqNamedApp op namesL args ≡ eqNamedApp op namesR args`
by unfolding `eqNamedApp` to `eqCoreApp` on both sides. -/
def alphaTermConvWitness {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) : ConvWitness :=
  .trans
    (.unfold eqSymNamedApp
      [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList namesL),
        encodeLayoutArgs codec args] [])
    (.symm (.unfold eqSymNamedApp
      [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList namesR),
        encodeLayoutArgs codec args] []))

/-- Full sequent-level MM0 `ConvWitness` converting `⟨hyps, op(namesL, args) ≡ op(namesL, args)⟩`
into `⟨hyps, op(namesL, args) ≡ op(namesR, args)⟩`. -/
def alphaSeqConvWitness (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) : ConvWitness :=
  .congruence eqSymSeq
    [ .refl (encodeClaimList codec hyps)
    , .refl (encodeScopedSort codec (Γ, s))
    , .refl (encodeLayoutTerm codec (.app op namesL args))
    , alphaTermConvWitness codec op namesL namesR args ]

omit [DecidableEq S.Srt] in
private theorem unfold_namedApp_checks {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (names : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) :
    ConvWitness.Checks eqTermSignature eqDefinitions []
      (.unfold eqSymNamedApp
        [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names),
          encodeLayoutArgs codec args] [])
      (encodeLayoutTerm codec (.app op names args))
      (Preterm.applyArgs (.term eqSymCoreApp)
        [encodeEqNat (codec.encOp op), encodeLayoutArgs codec args])
      eqTermSort := by
  have hterm : eqTermSignature eqSymNamedApp =
      some (mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort) := rfl
  have hdef : eqDefinitions eqSymNamedApp =
      some ⟨[], Preterm.applyArgs (.term eqSymCoreApp) [.var 0, .var 2]⟩ := rfl
  have hfits : List.Forall₂ (Preterm.FitsBinder eqTermSignature [])
      [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names),
        encodeLayoutArgs codec args]
      (mkRegularTermDecl [eqNatSort, eqNatListSort, eqTermListSort] eqTermSort).arguments :=
    .cons (.regular (encodeEqNat_hasType [] _))
      (.cons (.regular (encodeEqNatList_hasType [] _))
        (.cons (.regular (encodeLayoutArgs_hasType codec [] args)) .nil))
  have hfresh : Definition.FreshDummies []
      [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names),
        encodeLayoutArgs codec args] [] [] :=
    .nil _
  have hsub : Preterm.Substitutes
      (Substitution.ofList (Definition.substitutionValues
        [encodeEqNat (codec.encOp op), encodeEqNatList (namesToNatList names),
          encodeLayoutArgs codec args] []))
      (Preterm.applyArgs (.term eqSymCoreApp) [.var 0, .var 2])
      (Preterm.applyArgs (.term eqSymCoreApp)
        [encodeEqNat (codec.encOp op), encodeLayoutArgs codec args]) :=
    .app (.app (.term eqSymCoreApp) (.var rfl)) (.var rfl)
  have hcoreType : Preterm.HasType eqTermSignature []
      (Preterm.applyArgs (.term eqSymCoreApp)
        [encodeEqNat (codec.encOp op), encodeLayoutArgs codec args]) [] eqTermSort :=
    .regular
      (.regular (.term (show eqTermSignature eqSymCoreApp =
        some (mkRegularTermDecl [eqNatSort, eqTermListSort] eqTermSort) from rfl))
        (encodeEqNat_hasType [] _))
      (encodeLayoutArgs_hasType codec [] args)
  exact .unfold hterm (.intro hterm hdef hfits hfresh hsub) hcoreType

omit [DecidableEq S.Srt] in
theorem alphaSeqConvWitness_checks (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) :
    ConvWitness.Checks eqTermSignature eqDefinitions []
      (alphaSeqConvWitness codec hyps op namesL namesR args)
      (encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesL args⟩⟩)
      (encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesR args⟩⟩)
      eqSeqSort := by
  have htermConv : ConvWitness.Checks eqTermSignature eqDefinitions []
      (alphaTermConvWitness codec op namesL namesR args)
      (encodeLayoutTerm codec (.app op namesL args))
      (encodeLayoutTerm codec (.app op namesR args))
      eqTermSort :=
    .trans (unfold_namedApp_checks codec op namesL args)
      (.symm (unfold_namedApp_checks codec op namesR args))
  exact .congruence
    (show eqTermSignature eqSymSeq =
      some (mkRegularTermDecl [eqClaimListSort, eqScopeSort, eqTermSort, eqTermSort] eqSeqSort) from rfl)
    (.cons (.regular (encodeClaimList_hasType codec [] hyps))
      (.regular (encodeClaimList_hasType codec [] hyps))
      (.refl (encodeClaimList_hasType codec [] hyps))
      (.cons (.regular (encodeScopedSort_hasType codec [] (Γ, s)))
        (.regular (encodeScopedSort_hasType codec [] (Γ, s)))
        (.refl (encodeScopedSort_hasType codec [] (Γ, s)))
        (.cons (.regular (encodeLayoutTerm_hasType codec [] (.app op namesL args)))
          (.regular (encodeLayoutTerm_hasType codec [] (.app op namesL args)))
          (.refl (encodeLayoutTerm_hasType codec [] (.app op namesL args)))
          (.cons (.regular (encodeLayoutTerm_hasType codec [] (.app op namesL args)))
            (.regular (encodeLayoutTerm_hasType codec [] (.app op namesR args)))
            htermConv .nil))))

/-! ### Compiling `ScopedEqDerivation` → MM0 `ProofWitness` with exact non-unit cost accounting -/

mutual

/-- Compile any higher-order binder-scoped recorded equality derivation into a genuine MM0
`ProofWitness`. Structural rules compile to `.theoremApp` nodes; `.alpha` compiles to a real
`.conversion` node using `ConvWitness.unfold` against `eqDefinitions`. -/
def compileEq {baseEq : List (ScopedEqClaim T)} :
    {j : HypScopedEq T} → ScopedEqDerivation T baseEq j → ProofWitness
  | _, .hypRef (hyps := hyps) (index := idx) _ =>
      .theoremApp (encEqRuleCode codec (.hypRef hyps idx)) [] []
  | _, .axiomStep (hyps := hyps) (index := idx) _ =>
      .theoremApp (encEqRuleCode codec (.axiomStep hyps idx)) [] []
  | _, .refl hyps (Γ := Γ) (s := s) t =>
      .theoremApp (encEqRuleCode codec (.refl hyps Γ s t)) [] []
  | _, .symm (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) d =>
      .theoremApp (encEqRuleCode codec (.symm hyps Γ s a b)) [] [compileEq d]
  | _, .trans (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) (c := c) d₁ d₂ =>
      .theoremApp (encEqRuleCode codec (.trans hyps Γ s a b c)) [] [compileEq d₁, compileEq d₂]
  | _, @ScopedEqDerivation.congr _ _ _ hyps Γ s op names argsL argsR ds =>
      .theoremApp (encEqRuleCode codec (.congr hyps Γ s op names argsL argsR)) [] (compileEqArgs ds)
  | _, .hypCut (hyps := hyps) (extra := extra) (target := target) d₁ d₂ =>
      .theoremApp (encEqRuleCode codec (.hypCut hyps extra target)) [] [compileEq d₁, compileEq d₂]
  | _, .alpha hyps (Γ := Γ) (s := s) op namesL namesR args =>
      .conversion (alphaSeqConvWitness codec hyps op namesL namesR args)
        (.theoremApp (encEqRuleCode codec (.refl hyps Γ s (.app op namesL args))) [] [])

def compileEqArgs {baseEq : List (ScopedEqClaim T)} :
    {hyps : List (ScopedEqClaim T)} → {as : List (MetaArity S)} → {Γ : Ctx S} →
    {argsL argsR : LayoutArgs T as Γ} →
    ScopedEqArgsDerivation T baseEq hyps argsL argsR → List ProofWitness
  | _, _, _, _, _, .nil => []
  | _, _, _, _, _, .cons hd tl => compileEq hd :: compileEqArgs tl

end

mutual

/-- Soundness of compilation: every compiled higher-order equality derivation passes MM0
`ProofWitness.Checks` in `eqScope codec T baseEq`. -/
theorem compileEq_checks {baseEq : List (ScopedEqClaim T)} :
    ∀ {j : HypScopedEq T} (d : ScopedEqDerivation T baseEq j),
      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
        (compileEq codec d) (encodeHypScopedEq codec j)
  | _, .hypRef (hyps := hyps) (index := idx) hget =>
      .theoremApp
        (by rw [eqTheorems_enc]; simp [EqRuleCode.instantiate?, hget])
        (eqDecl_instantiates codec [] _) .nil
  | _, .axiomStep (hyps := hyps) (index := idx) hget =>
      .theoremApp
        (by rw [eqTheorems_enc]; simp [EqRuleCode.instantiate?, hget])
        (eqDecl_instantiates codec [] _) .nil
  | _, .refl hyps (Γ := Γ) (s := s) t =>
      .theoremApp
        (by rw [eqTheorems_enc]; rfl)
        (eqDecl_instantiates codec [] _) .nil
  | _, .symm (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) d =>
      .theoremApp
        (by rw [eqTheorems_enc]; rfl)
        (eqDecl_instantiates codec [_] _)
        (.cons (compileEq_checks d) .nil)
  | _, .trans (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) (c := c) d₁ d₂ =>
      .theoremApp
        (by rw [eqTheorems_enc]; rfl)
        (eqDecl_instantiates codec [_, _] _)
        (.cons (compileEq_checks d₁) (.cons (compileEq_checks d₂) .nil))
  | _, @ScopedEqDerivation.congr _ _ _ hyps Γ s op names argsL argsR ds =>
      .theoremApp
        (by rw [eqTheorems_enc]; rfl)
        (eqDecl_instantiates codec (eqPremises hyps argsL argsR) _)
        (compileEqArgs_checks ds)
  | _, .hypCut (hyps := hyps) (extra := extra) (target := target) d₁ d₂ =>
      .theoremApp
        (by rw [eqTheorems_enc]; rfl)
        (eqDecl_instantiates codec [_, _] _)
        (.cons (compileEq_checks d₁) (.cons (compileEq_checks d₂) .nil))
  | _, .alpha hyps (Γ := Γ) (s := s) op namesL namesR args =>
      .conversion (alphaSeqConvWitness_checks codec hyps op namesL namesR args)
        (.theoremApp (by rw [eqTheorems_enc]; rfl) (eqDecl_instantiates codec [] _) .nil)

theorem compileEqArgs_checks {baseEq : List (ScopedEqClaim T)} :
    ∀ {hyps : List (ScopedEqClaim T)} {as : List (MetaArity S)} {Γ : Ctx S}
      {argsL argsR : LayoutArgs T as Γ}
      (ds : ScopedEqArgsDerivation T baseEq hyps argsL argsR),
      ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
        (compileEqArgs codec ds) ((eqPremises hyps argsL argsR).map (encodeHypScopedEq codec))
  | _, _, _, _, _, .nil => .nil
  | _, _, _, _, _, .cons hd tl => .cons (compileEq_checks hd) (compileEqArgs_checks tl)

end

theorem compileEq_accepted {baseEq : List (ScopedEqClaim T)} {j : HypScopedEq T}
    (d : ScopedEqDerivation T baseEq j) :
    (Systems.MM0.checker (eqScope codec T baseEq)).check (encodeHypScopedEq codec j)
      (compileEq codec d) = true :=
  Systems.MM0.checker_check_iff.mpr (compileEq_checks codec d)

/-! ### Parametric non-unit witness size accounting (no unit-cost equality assumption) -/

/-- Exact MM0 conversion-witness cost of an `.alpha` step: explicitly tracks the encoded
hypotheses, scope, and term sizes of `alphaSeqConvWitness` (strictly greater than unit cost `1`). -/
def alphaStepWitnessCost (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) : Nat :=
  Cost.convSize (alphaSeqConvWitness codec hyps op namesL namesR args) + 2

omit [DecidableEq S.Srt] in
/-- Strictly non-unit lower bound on every recorded `.alpha` conversion step. -/
theorem alphaStepWitnessCost_gt_one (hyps : List (ScopedEqClaim T)) {Γ : Ctx S} {s : S.Srt}
    (op : S.Op s) (namesL namesR : Names (T.layout op).slots)
    (args : LayoutArgs T (S.arity op) Γ) :
    1 < alphaStepWitnessCost codec hyps op namesL namesR args := by
  unfold alphaStepWitnessCost
  omega

mutual

/-- Exact parametric witness-size function over `ScopedEqDerivation` charging `1` per
structural step and `alphaStepWitnessCost` (explicit conversion-witness size + refl leaf + node)
per `.alpha` conversion step. -/
def eqDerivationWitnessCost {baseEq : List (ScopedEqClaim T)} :
    {j : HypScopedEq T} → ScopedEqDerivation T baseEq j → Nat
  | _, .hypRef _ | _, .axiomStep _ | _, .refl _ _ => 1
  | _, .symm d => eqDerivationWitnessCost d + 1
  | _, .trans d₁ d₂ => eqDerivationWitnessCost d₁ + eqDerivationWitnessCost d₂ + 1
  | _, .congr _ _ _ ds => eqArgsDerivationWitnessCost ds + 1
  | _, .hypCut d₁ d₂ => eqDerivationWitnessCost d₁ + eqDerivationWitnessCost d₂ + 1
  | _, .alpha hyps op namesL namesR args =>
      alphaStepWitnessCost codec hyps op namesL namesR args

def eqArgsDerivationWitnessCost {baseEq : List (ScopedEqClaim T)} :
    {hyps : List (ScopedEqClaim T)} → {as : List (MetaArity S)} → {Γ : Ctx S} →
    {argsL argsR : LayoutArgs T as Γ} →
    ScopedEqArgsDerivation T baseEq hyps argsL argsR → Nat
  | _, _, _, _, _, .nil => 0
  | _, _, _, _, _, .cons hd tl => eqDerivationWitnessCost hd + eqArgsDerivationWitnessCost tl

end

end EqRuleTable

section EqCostProof

variable {S : Signature} (codec : BindingCodec S) {T : LayoutTable S}

mutual

/-- **Exact non-unit witness-size preservation**: `Cost.proofSize (compileEq codec d)` equals
`eqDerivationWitnessCost codec d` node for node, charging the full `Cost.convSize` of every
recorded conversion step. -/
theorem compileEq_proofSize {baseEq : List (ScopedEqClaim T)} :
    ∀ {j : HypScopedEq T} (d : ScopedEqDerivation T baseEq j),
      Cost.proofSize (compileEq codec d) = eqDerivationWitnessCost codec d
  | _, .hypRef _ => rfl
  | _, .axiomStep _ => rfl
  | _, .refl _ _ => rfl
  | _, .symm d => by
      simp [compileEq, Cost.proofSize, Cost.proofSizes, sizes, eqDerivationWitnessCost,
        compileEq_proofSize d]
  | _, .trans d₁ d₂ => by
      simp [compileEq, Cost.proofSize, Cost.proofSizes, sizes, eqDerivationWitnessCost,
        compileEq_proofSize d₁, compileEq_proofSize d₂]
  | _, .congr _ _ _ ds => by
      simp [compileEq, Cost.proofSize, sizes, eqDerivationWitnessCost,
        compileEqArgs_proofSize ds]
  | _, .hypCut d₁ d₂ => by
      simp [compileEq, Cost.proofSize, Cost.proofSizes, sizes, eqDerivationWitnessCost,
        compileEq_proofSize d₁, compileEq_proofSize d₂]
  | _, .alpha hyps op namesL namesR args => by
      simp [compileEq, Cost.proofSize, Cost.proofSizes, sizes, eqDerivationWitnessCost,
        alphaStepWitnessCost]

theorem compileEqArgs_proofSize {baseEq : List (ScopedEqClaim T)} :
    ∀ {hyps : List (ScopedEqClaim T)} {as : List (MetaArity S)} {Γ : Ctx S}
      {argsL argsR : LayoutArgs T as Γ}
      (ds : ScopedEqArgsDerivation T baseEq hyps argsL argsR),
      Cost.proofSizes (compileEqArgs codec ds) = eqArgsDerivationWitnessCost codec ds
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons hd tl => by
      simp [compileEqArgs, Cost.proofSizes, eqArgsDerivationWitnessCost,
        compileEq_proofSize hd, compileEqArgs_proofSize tl]

end

end EqCostProof

section EqRuleTable

variable {S : Signature} [DecidableEq S.Srt] (codec : BindingCodec S) {T : LayoutTable S}

/-! ### Exact MM0 ↔ `ScopedEqRule` soundness, authority, and data-level read-back -/

/-- Exact MM0 kernel soundness for `eqScope` (including arbitrary `eqDefinitions` conversions):
any MM0 `Derives` of `e` yields a `HypScopedEq` `j` with identical `normEqPreterm` whose
derivation holds in `ScopedEqRule T baseEq`. -/
theorem mm0_eq_derives_sound_aux {baseEq : List (ScopedEqClaim T)} {e : Preterm}
    (h : Kernel.Derives eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] [] e) :
    ∃ j : HypScopedEq T,
      normEqPreterm e = normEqPreterm (encodeHypScopedEq codec j) ∧
      Derives (ScopedEqRule T baseEq) j := by
  induction h using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        ∀ x ∈ es, ∃ j : HypScopedEq T,
          normEqPreterm x = normEqPreterm (encodeHypScopedEq codec j) ∧
          Derives (ScopedEqRule T baseEq) j) with
  | hypothesis m => cases m
  | conversion hconv _ ih =>
      obtain ⟨j, hnorm, hder⟩ := ih
      exact ⟨j, (normEqPreterm_of_converts hconv).symm.trans hnorm, hder⟩
  | @theoremApp idx decl args inst hknown hinst _ ih =>
      unfold eqTheorems at hknown
      cases hdec : decEqRuleCode? codec T idx with
      | none => simp [hdec] at hknown
      | some code =>
          simp only [hdec, Option.bind_some] at hknown
          cases hi : code.instantiate? baseEq with
          | none => simp [hi] at hknown
          | some pair =>
              rcases pair with ⟨ps, concl⟩
              simp only [hi, Option.map_some, Option.some.injEq] at hknown
              subst hknown
              obtain ⟨rfl, rfl⟩ := eqDecl_instantiates_inv codec hinst
              have hps : ∀ p ∈ ps, Derives (ScopedEqRule T baseEq) p := by
                intro p mp
                obtain ⟨j', hnorm, hder⟩ := ih (encodeHypScopedEq codec p) (List.mem_map.mpr ⟨p, mp, rfl⟩)
                obtain ⟨hhyps, hscope, hl, hr⟩ := normEqPreterm_encodeHypScopedEq_inv codec hnorm
                obtain ⟨d'⟩ := (derives_scopedEq_iff_nonempty j').mp hder
                rcases p with ⟨hp, ⟨pp, lp, rp⟩⟩
                rcases j' with ⟨hj, ⟨pj, lj, rj⟩⟩
                dsimp only at hhyps hscope hl hr
                subst hhyps; subst hscope
                exact scopedEqDerivation_sound (transportEraseEq d' hl.symm hr.symm)
              have hrule : ScopedEqRule T baseEq ps concl := by
                cases code with
                | hypRef hyps i =>
                    simp only [EqRuleCode.instantiate?, Option.map_eq_some_iff] at hi
                    obtain ⟨c, hget, heq⟩ := hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                    exact .hypRef hget
                | axiomStep hyps i =>
                    simp only [EqRuleCode.instantiate?, Option.map_eq_some_iff] at hi
                    obtain ⟨c, hget, heq⟩ := hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                    exact .axiomStep hget
                | refl hyps Γ s t =>
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                    exact .refl hyps t
                | symm hyps Γ s a b =>
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                    exact .symm hyps a b
                | trans hyps Γ s a b c =>
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                    exact .trans hyps a b c
                | congr hyps Γ s op names argsL argsR =>
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                    exact .congr hyps op names argsL argsR
                | hypCut hyps extra target =>
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                    exact .hypCut hyps extra target
              exact ⟨concl, rfl, .node ps concl hrule hps⟩
  | nil => rename_i _ m; cases m
  | cons _ _ ih1 ih2 =>
      rename_i x mx
      rcases List.mem_cons.mp mx with rfl | mrest
      · exact ih1
      · exact ih2 x mrest

/-- **Exact MM0 authority for higher-order binder-scoped recorded equality**:
MM0 (with real definition `eqNamedApp := eqCoreApp`) proves `encodeHypScopedEq codec j`
if and only if `Derives (ScopedEqRule T baseEq) j` holds. -/
theorem mm0_eq_authority {baseEq : List (ScopedEqClaim T)} (j : HypScopedEq T) :
    (Systems.MM0.signature (eqScope codec T baseEq)).Provable (encodeHypScopedEq codec j) ↔
      Derives (ScopedEqRule T baseEq) j := by
  rw [Systems.MM0.provable_iff]
  constructor
  · intro h
    obtain ⟨j', hnorm, hder⟩ := mm0_eq_derives_sound_aux codec h
    obtain ⟨hhyps, hscope, hl, hr⟩ := normEqPreterm_encodeHypScopedEq_inv codec hnorm
    obtain ⟨d'⟩ := (derives_scopedEq_iff_nonempty j').mp hder
    rcases j with ⟨hj, ⟨pj, lj, rj⟩⟩
    rcases j' with ⟨hj', ⟨pj', lj', rj'⟩⟩
    dsimp only at hhyps hscope hl hr
    subst hhyps; subst hscope
    exact scopedEqDerivation_sound (transportEraseEq d' hl.symm hr.symm)
  · intro h
    obtain ⟨d⟩ := (derives_scopedEq_iff_nonempty j).mp h
    exact (compileEq_checks codec d).derives

/-! ### Constructive data-level read-back for `compileEq` (exact node-for-node round-trip) -/

/-- Exact read-back helper recovering the `ScopedEqDerivation` from a compiled MM0 `ProofWitness`
(and any accepted MM0 `ProofWitness` in `eqScope`, reconstructing `.alpha` from its exact
`ConvWitness.unfold` shape and using `transportEraseEq` for arbitrary conversions). -/
theorem eqHyp_false {baseEq : List (ScopedEqClaim T)} {e : Preterm} {idx : Nat}
    (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] [] (.hyp idx) e) :
    False := by
  cases h with
  | hyp hget => simp at hget

theorem eqTheoremApp_inv {baseEq : List (ScopedEqClaim T)} {idx : Nat}
    {args : List Preterm} {children : List ProofWitness} {e : Preterm}
    (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
      (.theoremApp idx args children) e) :
    ∃ code ps concl,
      decEqRuleCode? codec T idx = some code ∧
      code.instantiate? baseEq = some (ps, concl) ∧
      e = encodeHypScopedEq codec concl ∧
      ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
        children (ps.map (encodeHypScopedEq codec)) := by
  cases h with
  | theoremApp hknown hinst hcl =>
      unfold eqTheorems at hknown
      cases hdec : decEqRuleCode? codec T idx with
      | none => simp [hdec] at hknown
      | some code =>
          simp only [hdec, Option.bind_some] at hknown
          cases hi : code.instantiate? baseEq with
          | none => simp [hi] at hknown
          | some pair =>
              rcases pair with ⟨ps, concl⟩
              simp only [hi, Option.map_some, Option.some.injEq] at hknown
              subst hknown
              obtain ⟨rfl, rfl⟩ := eqDecl_instantiates_inv codec hinst
              exact ⟨code, ps, concl, rfl, hi, rfl, hcl⟩

theorem eqConversion_inv {baseEq : List (ScopedEqClaim T)} {cw : ConvWitness}
    {child : ProofWitness} {e : Preterm}
    (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
      (.conversion cw child) e) :
    ∃ left, normEqPreterm left = normEqPreterm e ∧
      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] [] child left := by
  cases h with
  | conversion hconv hchild =>
      exact ⟨_, normEqPreterm_of_converts hconv.derives, hchild⟩

/-- Pattern-match helper recognizing compiled `.alpha` conversion witnesses (`alphaSeqConvWitness`
applied to a compiled `.refl` leaf). -/
def tryReadAlpha? (baseEq : List (ScopedEqClaim T)) (cw : ConvWitness) (child : ProofWitness) :
    Option (Σ j : HypScopedEq T, ScopedEqDerivation T baseEq j) :=
  match cw, child with
  | .congruence 18 [_, _, _, .trans (.unfold 7 [_, _, _] []) (.symm (.unfold 7 [_, namesRPre, _] []))],
    .theoremApp idx [] [] =>
      match decEqRuleCode? codec T idx with
      | some (.refl hyps Γ s (.app op namesL args)) =>
          ((decodeEqNatList? namesRPre).bind (namesOfNatList? (T.layout op).slots)).map fun namesR =>
            ⟨⟨hyps, ⟨(Γ, s), .app op namesL args, .app op namesR args⟩⟩,
              .alpha hyps op namesL namesR args⟩
      | _ => none
  | _, _ => none

omit [DecidableEq S.Srt] in
/-- Computable transport of a `ScopedEqDerivation` across equal hypotheses, equal scope, and
equal normalized MM0 encoding (erased core). -/
def transportHypScopedEq {baseEq : List (ScopedEqClaim T)}
    {j₁ j₂ : HypScopedEq T}
    (hhyps : j₁.hyps = j₂.hyps)
    (hscope : j₁.claim.scope = j₂.claim.scope)
    (hnorm : normEqPreterm (encodeHypScopedEq codec j₁) =
      normEqPreterm (encodeHypScopedEq codec j₂))
    (d : ScopedEqDerivation T baseEq j₁) :
    ScopedEqDerivation T baseEq j₂ := by
  rcases j₁ with ⟨h₁, ⟨p₁, l₁, r₁⟩⟩
  rcases j₂ with ⟨h₂, ⟨p₂, l₂, r₂⟩⟩
  dsimp only at hhyps hscope
  subst hhyps; subst hscope
  have hterms := normEqPreterm_encodeHypScopedEq_terms codec hnorm
  exact transportEraseEq d hterms.1 hterms.2

mutual

/-- Constructive read-back from ANY checked MM0 `ProofWitness` in `eqScope` into a certified
`HypScopedEq` derivation whose `normEqPreterm` matches the witnessed MM0 expression. -/
def readBackEqCore {baseEq : List (ScopedEqClaim T)} :
    (w : ProofWitness) → {e : Preterm} →
    ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] [] w e →
    Σ j : HypScopedEq T,
      PLift (normEqPreterm e = normEqPreterm (encodeHypScopedEq codec j)) ×
      ScopedEqDerivation T baseEq j
  | .hyp _, _, h => False.elim (eqHyp_false codec h)
  | .conversion cw child, e, h =>
      match tryReadAlpha? codec baseEq cw child with
      | some ⟨jAlpha, dAlpha⟩ =>
          if hnorm : normEqPreterm e = normEqPreterm (encodeHypScopedEq codec jAlpha) then
            ⟨jAlpha, ⟨hnorm⟩, dAlpha⟩
          else
            match hres : ProofWitness.proof? eqTermSignature eqDefinitions
                (eqTheorems codec T baseEq) [] [] child with
            | none => False.elim (by
                obtain ⟨_, _, hc⟩ := eqConversion_inv codec h
                rw [hc.eval] at hres; cases hres)
            | some left =>
                have hleft : normEqPreterm left = normEqPreterm e := by
                  obtain ⟨l', hne, hc⟩ := eqConversion_inv codec h
                  obtain rfl := Option.some.inj (hc.eval.symm.trans hres)
                  exact hne
                match readBackEqCore child (ProofWitness.proof_sound hres) with
                | ⟨j, ⟨hj⟩, d⟩ => ⟨j, ⟨hleft.symm.trans hj⟩, d⟩
      | none =>
          match hres : ProofWitness.proof? eqTermSignature eqDefinitions
              (eqTheorems codec T baseEq) [] [] child with
          | none => False.elim (by
              obtain ⟨_, _, hc⟩ := eqConversion_inv codec h
              rw [hc.eval] at hres; cases hres)
          | some left =>
              have hleft : normEqPreterm left = normEqPreterm e := by
                obtain ⟨l', hne, hc⟩ := eqConversion_inv codec h
                obtain rfl := Option.some.inj (hc.eval.symm.trans hres)
                exact hne
              match readBackEqCore child (ProofWitness.proof_sound hres) with
              | ⟨j, ⟨hj⟩, d⟩ => ⟨j, ⟨hleft.symm.trans hj⟩, d⟩
  | .theoremApp idx args children, e, h =>
      match hdec : decEqRuleCode? codec T idx with
      | none =>
          False.elim (by
            obtain ⟨_, _, _, hdec', _, _, _⟩ := eqTheoremApp_inv codec h
            rw [hdec] at hdec'; cases hdec')
      | some code =>
          match code with
          | .hypRef hyps i =>
              match hget : hyps[i]? with
              | none =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, _⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp [EqRuleCode.instantiate?, hget] at hi')
              | some c =>
                  have he : e = encodeHypScopedEq codec ⟨hyps, c⟩ := by
                    obtain ⟨code', _, _, hdec', hi', he', _⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, hget, Option.map_some, Option.some.injEq] at hi'
                    obtain ⟨_, rfl⟩ := Prod.mk.inj hi'; exact he'
                  Sigma.mk ⟨hyps, c⟩ (⟨by rw [he]⟩, .hypRef hget)
          | .axiomStep hyps i =>
              match hget : baseEq[i]? with
              | none =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, _⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp [EqRuleCode.instantiate?, hget] at hi')
              | some c =>
                  have he : e = encodeHypScopedEq codec ⟨hyps, c⟩ := by
                    obtain ⟨code', _, _, hdec', hi', he', _⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, hget, Option.map_some, Option.some.injEq] at hi'
                    obtain ⟨_, rfl⟩ := Prod.mk.inj hi'; exact he'
                  Sigma.mk ⟨hyps, c⟩ (⟨by rw [he]⟩, .axiomStep hget)
          | .refl hyps Γ s t =>
              have he : e = encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), t, t⟩⟩ := by
                obtain ⟨code', _, _, hdec', hi', he', _⟩ := eqTheoremApp_inv codec h
                obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                obtain ⟨_, rfl⟩ := Prod.mk.inj hi'; exact he'
              Sigma.mk ⟨hyps, ⟨(Γ, s), t, t⟩⟩ (⟨by rw [he]⟩, .refl hyps t)
          | .symm hyps Γ s a b =>
              match children with
              | [w1] =>
                  have hinv : e = encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), b, a⟩⟩ ∧
                      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                        w1 (encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), a, b⟩⟩) := by
                    obtain ⟨code', _, _, hdec', hi', he', hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    cases hcl with
                    | cons hc1 _ => exact ⟨he', hc1⟩
                  Sigma.mk ⟨hyps, ⟨(Γ, s), b, a⟩⟩ (⟨by rw [hinv.1]⟩,
                    .symm (readBackEqAt w1 ⟨hyps, ⟨(Γ, s), a, b⟩⟩ hinv.2))
              | [] =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    have hl := hcl.length_eq; simp at hl)
              | _ :: _ :: _ =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    have hl := hcl.length_eq; simp at hl)
          | .trans hyps Γ s a b c =>
              match children with
              | [w1, w2] =>
                  have hinv : e = encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), a, c⟩⟩ ∧
                      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                        w1 (encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), a, b⟩⟩) ∧
                      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                        w2 (encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), b, c⟩⟩) := by
                    obtain ⟨code', _, _, hdec', hi', he', hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    cases hcl with
                    | cons hc1 hcl' =>
                        cases hcl' with
                        | cons hc2 _ => exact ⟨he', hc1, hc2⟩
                  Sigma.mk ⟨hyps, ⟨(Γ, s), a, c⟩⟩ (⟨by rw [hinv.1]⟩,
                    .trans (readBackEqAt w1 ⟨hyps, ⟨(Γ, s), a, b⟩⟩ hinv.2.1)
                           (readBackEqAt w2 ⟨hyps, ⟨(Γ, s), b, c⟩⟩ hinv.2.2))
              | [] | [_] | _ :: _ :: _ :: _ =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    have hl := hcl.length_eq; simp at hl)
          | .congr hyps Γ s op names argsL argsR =>
              have hinv : e = encodeHypScopedEq codec ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩ ∧
                  ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                    children ((eqPremises hyps argsL argsR).map (encodeHypScopedEq codec)) := by
                obtain ⟨code', _, _, hdec', hi', he', hcl⟩ := eqTheoremApp_inv codec h
                obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                exact ⟨he', hcl⟩
              Sigma.mk ⟨hyps, ⟨(Γ, s), .app op names argsL, .app op names argsR⟩⟩ (⟨by rw [hinv.1]⟩,
                .congr hyps op names (readBackEqArgs hyps argsL argsR children hinv.2))
          | .hypCut hyps extra target =>
              match children with
              | [w1, w2] =>
                  have hinv : e = encodeHypScopedEq codec ⟨hyps, target⟩ ∧
                      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                        w1 (encodeHypScopedEq codec ⟨hyps, extra⟩) ∧
                      ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
                        w2 (encodeHypScopedEq codec ⟨extra :: hyps, target⟩) := by
                    obtain ⟨code', _, _, hdec', hi', he', hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    cases hcl with
                    | cons hc1 hcl' =>
                        cases hcl' with
                        | cons hc2 _ => exact ⟨he', hc1, hc2⟩
                  Sigma.mk ⟨hyps, target⟩ (⟨by rw [hinv.1]⟩,
                    .hypCut (readBackEqAt w1 ⟨hyps, extra⟩ hinv.2.1)
                            (readBackEqAt w2 ⟨extra :: hyps, target⟩ hinv.2.2))
              | [] | [_] | _ :: _ :: _ :: _ =>
                  False.elim (by
                    obtain ⟨code', _, _, hdec', hi', _, hcl⟩ := eqTheoremApp_inv codec h
                    obtain rfl := Option.some.inj (hdec'.symm.trans hdec)
                    simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi'
                    have hl := hcl.length_eq; simp at hl)
termination_by w _ _ => 2 * sizeOf w

def readBackEqAt {baseEq : List (ScopedEqClaim T)}
    (w : ProofWitness) (j : HypScopedEq T)
    (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
      w (encodeHypScopedEq codec j)) :
    ScopedEqDerivation T baseEq j :=
  match readBackEqCore w h with
  | ⟨j', ⟨hnorm⟩, d'⟩ =>
      if hEq : encodeHypScopedEq codec j' = encodeHypScopedEq codec j then
        (encodeHypScopedEq_injective codec hEq) ▸ d'
      else
        transportHypScopedEq codec
          (normEqPreterm_encodeHypScopedEq_hyps codec hnorm.symm)
          (normEqPreterm_encodeHypScopedEq_scope codec hnorm.symm)
          hnorm.symm d'
termination_by 2 * sizeOf w + 1

def readBackEqArgs {baseEq : List (ScopedEqClaim T)} (hyps : List (ScopedEqClaim T)) :
    {as : List (MetaArity S)} → {Γ : Ctx S} →
    (argsL argsR : LayoutArgs T as Γ) → (children : List ProofWitness) →
    ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
      children ((eqPremises hyps argsL argsR).map (encodeHypScopedEq codec)) →
    ScopedEqArgsDerivation T baseEq hyps argsL argsR
  | [], _, .nil, .nil, [], _ => .nil
  | [], _, .nil, .nil, _ :: _, h => False.elim (by cases h)
  | _ :: _, _, .cons _ _, .cons _ _, [], h => False.elim (by cases h)
  | (bs, s) :: _, Γ, .cons hdL tlL, .cons hdR tlR, c :: cs, h =>
      have hhd : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
          c (encodeHypScopedEq codec ⟨hyps, ⟨(bs ++ Γ, s), hdL, hdR⟩⟩) := by
        cases h with | cons hc _ => exact hc
      have htl : ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
          cs ((eqPremises hyps tlL tlR).map (encodeHypScopedEq codec)) := by
        cases h with | cons _ hr => exact hr
      .cons (readBackEqAt c ⟨hyps, ⟨(bs ++ Γ, s), hdL, hdR⟩⟩ hhd) (readBackEqArgs hyps tlL tlR cs htl)
termination_by _ _ _ _ children _ => 2 * sizeOf children

end

/-- Public data-level read-back from ANY accepted MM0 `ProofWitness` in `eqScope`. -/
def readBackEq {baseEq : List (ScopedEqClaim T)} (j : HypScopedEq T) (w : ProofWitness)
    (ok : (Systems.MM0.checker (eqScope codec T baseEq)).check (encodeHypScopedEq codec j) w = true) :
    ScopedEqDerivation T baseEq j :=
  readBackEqAt codec w j (Systems.MM0.checker_check_iff.mp ok)

private theorem readBackEqAt_eq_of_core {baseEq : List (ScopedEqClaim T)}
    {w : ProofWitness} {j : HypScopedEq T}
    (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
      w (encodeHypScopedEq codec j))
    (d : ScopedEqDerivation T baseEq j)
    (hcore : readBackEqCore codec w h = ⟨j, ⟨rfl⟩, d⟩) :
    readBackEqAt codec w j h = d := by
  rw [readBackEqAt.eq_def, hcore]
  simp

mutual

/-- Exact node-for-node read-back round-trip on every compiled `ScopedEqDerivation`
(including `.alpha` conversion steps!). -/
theorem readBackEq_compileEq {baseEq : List (ScopedEqClaim T)} :
    ∀ {j : HypScopedEq T} (d : ScopedEqDerivation T baseEq j)
      (h : ProofWitness.Checks eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
        (compileEq codec d) (encodeHypScopedEq codec j)),
      readBackEqAt codec (compileEq codec d) j h = d
  | _, .hypRef (hyps := hyps) (index := idx) hget, h => by
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        split
        · rename_i hnone; rw [hget] at hnone; cases hnone
        · rename_i c' hsome'
          rw [hget] at hsome'
          obtain rfl := Option.some.inj hsome'.symm
          rfl
  | _, .axiomStep (hyps := hyps) (index := idx) hget, h => by
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        split
        · rename_i hnone; rw [hget] at hnone; cases hnone
        · rename_i c' hsome'
          rw [hget] at hsome'
          obtain rfl := Option.some.inj hsome'.symm
          rfl
  | _, .refl hyps (Γ := Γ) (s := s) t, h => by
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        rfl
  | _, .symm (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) d, h => by
      have ih := readBackEq_compileEq d (compileEq_checks codec d)
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        rw [ih]
  | _, .trans (hyps := hyps) (Γ := Γ) (s := s) (a := a) (b := b) (c := c) d₁ d₂, h => by
      have ih₁ := readBackEq_compileEq d₁ (compileEq_checks codec d₁)
      have ih₂ := readBackEq_compileEq d₂ (compileEq_checks codec d₂)
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        rw [ih₁, ih₂]
  | _, @ScopedEqDerivation.congr _ _ _ hyps Γ s op names argsL argsR ds, h => by
      have ih := readBackEqArgs_compileEqArgs ds (compileEqArgs_checks codec ds)
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        rw [ih]
  | _, .hypCut (hyps := hyps) (extra := extra) (target := target) d₁ d₂, h => by
      have ih₁ := readBackEq_compileEq d₁ (compileEq_checks codec d₁)
      have ih₂ := readBackEq_compileEq d₂ (compileEq_checks codec d₂)
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      dsimp only
      split
      · rename_i hnone; rw [decEqRuleCode?_enc] at hnone; cases hnone
      · rename_i code hsome
        rw [decEqRuleCode?_enc] at hsome
        obtain rfl := Option.some.inj hsome.symm
        dsimp only
        rw [ih₁, ih₂]
  | _, .alpha hyps (Γ := Γ) (s := s) op namesL namesR args, h => by
      dsimp only [compileEq] at h ⊢
      apply readBackEqAt_eq_of_core codec h
      rw [readBackEqCore.eq_def]
      simp [tryReadAlpha?, alphaSeqConvWitness, alphaTermConvWitness, decEqRuleCode?_enc,
        decodeEqNatList?_encodeEqNatList, namesOfNatList?_namesToNatList]

theorem readBackEqArgs_compileEqArgs {baseEq : List (ScopedEqClaim T)} :
    ∀ {hyps : List (ScopedEqClaim T)} {as : List (MetaArity S)} {Γ : Ctx S}
      {argsL argsR : LayoutArgs T as Γ}
      (ds : ScopedEqArgsDerivation T baseEq hyps argsL argsR)
      (h : ProofWitness.ChecksList eqTermSignature eqDefinitions (eqTheorems codec T baseEq) [] []
        (compileEqArgs codec ds) ((eqPremises hyps argsL argsR).map (encodeHypScopedEq codec))),
      readBackEqArgs codec hyps argsL argsR (compileEqArgs codec ds) h = ds
  | _, _, _, _, _, .nil, h => by
      dsimp only [compileEqArgs] at h ⊢
      rw [readBackEqArgs.eq_def]
  | _, _, _, _, _, .cons hd tl, h => by
      have ih1 := readBackEq_compileEq hd (compileEq_checks codec hd)
      have ih2 := readBackEqArgs_compileEqArgs tl (compileEqArgs_checks codec tl)
      dsimp only [compileEqArgs] at h ⊢
      rw [readBackEqArgs.eq_def]
      exact congr (congrArg ScopedEqArgsDerivation.cons ih1) ih2

end

/-! ### Definition-free separation: without `eqDefinitions`, pure MM0 cannot rename binders -/

omit [DecidableEq S.Srt] in
private theorem layoutArgs_eq_of_eqPremises {hyps : List (ScopedEqClaim T)} :
    ∀ {as : List (MetaArity S)} {Δ : Ctx S} (aL aR : LayoutArgs T as Δ),
      (∀ p ∈ eqPremises hyps aL aR, p.claim.lhs = p.claim.rhs) → aL = aR
  | [], _, .nil, .nil, _ => rfl
  | _ :: _, _, .cons hdL tlL, .cons hdR tlR, hall => by
      have hhd : hdL = hdR := hall _ List.mem_cons_self
      have htl : tlL = tlR := layoutArgs_eq_of_eqPremises tlL tlR (fun p mp => hall p (List.mem_cons_of_mem _ mp))
      rw [hhd, htl]

omit [DecidableEq S.Srt] in
private theorem eqPremises_mem_hyps {hyps : List (ScopedEqClaim T)} :
    ∀ {as : List (MetaArity S)} {Δ : Ctx S} (aL aR : LayoutArgs T as Δ) {q : HypScopedEq T},
      q ∈ eqPremises hyps aL aR → q.hyps = hyps
  | [], _, .nil, .nil, _, h => by cases h
  | _ :: _, _, .cons _ tlL, .cons _ tlR, q, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · rfl
      · exact eqPremises_mem_hyps tlL tlR htl

/-- Without `eqDefinitions` (`definitions = fun _ => none`), every derivable closed sequent
in `eqScopeNoDefs codec T []` has syntactically identical `lhs = rhs` (exact binder spellings
included), proving that `eqDefinitions` genuinely extends beyond definition-free fragments. -/
theorem eqScopeNoDefs_pure_forces_syntactic_eq {j : HypScopedEq T}
    (h : Kernel.Derives eqTermSignature (fun _ => none) (eqTheorems codec T []) [] []
      (encodeHypScopedEq codec j)) :
    (∀ hyp ∈ j.hyps, hyp.lhs = hyp.rhs) → j.claim.lhs = j.claim.rhs := by
  suffices gen : ∀ {e : Preterm},
      Kernel.Derives eqTermSignature (fun _ => none) (eqTheorems codec T []) [] [] e →
      ∀ j : HypScopedEq T, e = encodeHypScopedEq codec j →
        (∀ hyp ∈ j.hyps, hyp.lhs = hyp.rhs) → j.claim.lhs = j.claim.rhs by
    exact gen h j rfl
  intro e hd
  induction hd using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        ∀ x ∈ es, ∀ j : HypScopedEq T, x = encodeHypScopedEq codec j →
          (∀ hyp ∈ j.hyps, hyp.lhs = hyp.rhs) → j.claim.lhs = j.claim.rhs) with
  | hypothesis m => cases m
  | conversion hconv _ ih =>
      intro j he hhyps
      have hsame := Converts.eq_of_no_definitions (fun _ => rfl) hconv
      exact ih j (hsame.trans he) hhyps
  | @theoremApp idx decl args inst hknown hinst _ ih =>
      intro j he hhyps
      unfold eqTheorems at hknown
      cases hdec : decEqRuleCode? codec T idx with
      | none => simp [hdec] at hknown
      | some code =>
          simp only [hdec, Option.bind_some] at hknown
          cases hi : code.instantiate? [] with
          | none => simp [hi] at hknown
          | some pair =>
              rcases pair with ⟨ps, concl⟩
              simp only [hi, Option.map_some, Option.some.injEq] at hknown
              subst hknown
              obtain ⟨rfl, rfl⟩ := eqDecl_instantiates_inv codec hinst
              have hjEq : concl = j := by
                rcases concl with ⟨hc, ⟨pc, lc, rc⟩⟩
                rcases j with ⟨hj, ⟨pj, lj, rj⟩⟩
                simp only [encodeHypScopedEq, Preterm.applyArgs, Preterm.app.injEq, true_and] at he
                obtain ⟨⟨⟨hh, hp⟩, hl⟩, hr⟩ := he
                obtain rfl := encodeClaimList_injective codec hh
                obtain rfl := encodeScopedSort_injective codec hp
                obtain rfl := encodeLayoutTerm_injective codec hl
                obtain rfl := encodeLayoutTerm_injective codec hr
                rfl
              subst hjEq
              cases code with
              | hypRef hyps i =>
                  simp only [EqRuleCode.instantiate?, Option.map_eq_some_iff] at hi
                  obtain ⟨c, hget, heq⟩ := hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
                  exact hhyps c (List.mem_of_getElem? hget)
              | axiomStep hyps i => simp [EqRuleCode.instantiate?] at hi
              | refl hyps Γ s t =>
                  simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                  rfl
              | symm hyps Γ s a b =>
                  simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                  exact (ih _ List.mem_cons_self _ rfl hhyps).symm
              | trans hyps Γ s a b c =>
                  simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                  exact (ih _ List.mem_cons_self _ rfl hhyps).trans
                    (ih _ (List.mem_cons_of_mem _ List.mem_cons_self) _ rfl hhyps)
              | congr hyps Γ s op names argsL argsR =>
                  simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                  exact congrArg (LayoutTerm.app op names)
                    (layoutArgs_eq_of_eqPremises argsL argsR fun p mp =>
                      ih _ (List.mem_map.mpr ⟨p, mp, rfl⟩) p rfl (by
                        rw [eqPremises_mem_hyps argsL argsR mp]; exact hhyps))
              | hypCut hyps extra target =>
                  simp only [EqRuleCode.instantiate?, Option.some.injEq] at hi
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hi
                  have hex := ih _ List.mem_cons_self ⟨hyps, extra⟩ rfl hhyps
                  refine ih _ (List.mem_cons_of_mem _ List.mem_cons_self) ⟨extra :: hyps, target⟩ rfl ?_
                  intro hyp mhyp
                  rcases List.mem_cons.mp mhyp with rfl | mtl
                  · exact hex
                  · exact hhyps hyp mtl
  | nil => rename_i _ m _ _ _; cases m
  | cons _ _ ih1 ih2 =>
      rename_i x mx j' hx' hh'
      rcases List.mem_cons.mp mx with rfl | mrest
      · exact ih1 j' hx' hh'
      · exact ih2 x mrest j' hx' hh'

end EqRuleTable

end ScopedEqExport

/-! ## Section 3: Shared Q-DAG (`Layout.Row`) to heap-shared MM0 binary streams (`Formats.MMB`) -/

section SharedDagMMBStreams

/-! ### Part 3A: General GSLT Q-DAG compilation to linear-size heap-shared `.mmb` streams -/

mutual

/-- Well-formed closed first-order GSLT preterms over `gsltTermSpecs`. -/
inductive GSLTPreterm : Nat → Preterm → Prop where
  | app {t : Nat} {argSorts : List Nat} {resSort : Nat} {args : List Preterm} :
      gsltTermSpecs[t]? = some (argSorts, resSort) →
      GSLTPreterms argSorts args →
      GSLTPreterm resSort (Preterm.applyArgs (.term t) args)

inductive GSLTPreterms : List Nat → List Preterm → Prop where
  | nil : GSLTPreterms [] []
  | cons {s : Nat} {ss : List Nat} {e : Preterm} {es : List Preterm} :
      GSLTPreterm s e → GSLTPreterms ss es → GSLTPreterms (s :: ss) (e :: es)

end

private theorem sorts_eq_of_forall₂_regular {ss₁ ss₂ : List Nat}
    (h : List.Forall₂ (fun b s => ∃ d, b = Binder.regular s d)
      (ss₁.map fun s => Binder.regular s ∅) ss₂) : ss₁ = ss₂ := by
  induction ss₁ generalizing ss₂ with
  | nil => cases h; rfl
  | cons s₁ ss₁ ih =>
      cases h with
      | cons h1 h2 =>
          obtain ⟨_, heq⟩ := h1
          cases heq
          exact congrArg (List.cons s₁) (ih h2)

private theorem gsltPreterm_of_hasType_aux {e : Preterm} {rem : List Binder} {res : Nat}
    (ht : Preterm.HasType gsltTermSignature [] e rem res) :
    ∀ (extra : List Preterm) (extraSorts : List Nat),
      List.Forall₂ (fun b s => ∃ d, b = Binder.regular s d) rem extraSorts →
      GSLTPreterms extraSorts extra →
      GSLTPreterm res (Preterm.applyArgs e extra) := by
  induction ht with
  | var hget => simp at hget
  | @term t d hknown =>
      intro extra extraSorts hrem hextra
      unfold gsltTermSignature at hknown
      cases hsp : gsltTermSpecs[t]? with
      | none => simp [hsp] at hknown
      | some spec =>
          simp only [hsp, Option.map_some, Option.some.injEq] at hknown
          subst hknown
          have hss : spec.1 = extraSorts := sorts_eq_of_forall₂_regular hrem
          subst hss
          exact .app hsp hextra
  | bound _ hget _ => simp at hget
  | regular _ _ ihf iha =>
      intro extra extraSorts hrem hextra
      have ha := iha [] [] .nil .nil
      exact ihf (_ :: extra) (_ :: extraSorts) (.cons ⟨_, rfl⟩ hrem) (.cons ha hextra)

theorem encodePattern_gsltPreterm (p : Pattern) : GSLTPreterm patSort (encodePattern p) :=
  gsltPreterm_of_hasType_aux (encodePattern_hasType [] p) [] [] .nil .nil

/-- Postorder MMB proof-command emitter for a first-order `Preterm`. -/
def emitMMBPretermGo : Preterm → List ProofCmd → List ProofCmd
  | .term t, argsCmds => argsCmds ++ [.term t]
  | .app f a, argsCmds => emitMMBPretermGo f (emitMMBPretermGo a [] ++ argsCmds)
  | .var i, argsCmds => .ref i :: argsCmds

/-- Postorder MMB proof-command list constructing a closed `Preterm` on top of the stack. -/
def emitMMBPreterm (e : Preterm) : List ProofCmd := emitMMBPretermGo e []

theorem emitMMBPretermGo_applyArgs (f : Preterm) (args : List Preterm) (tail : List ProofCmd) :
    emitMMBPretermGo (Preterm.applyArgs f args) tail =
      emitMMBPretermGo f (args.flatMap emitMMBPreterm ++ tail) := by
  induction args generalizing f tail with
  | nil => simp [Preterm.applyArgs]
  | cons a as ih =>
      simp only [Preterm.applyArgs, List.flatMap_cons, List.append_assoc]
      rw [ih]
      rfl

theorem emitMMBPreterm_applyArgs (t : Nat) (args : List Preterm) :
    emitMMBPreterm (Preterm.applyArgs (.term t) args) =
      args.flatMap emitMMBPreterm ++ [.term t] := by
  unfold emitMMBPreterm
  rw [emitMMBPretermGo_applyArgs, List.append_nil]
  rfl

/-- Preorder MMB unification stream for a `Preterm`. -/
def unifyOfPreterm : Preterm → List UnifyCmd → List UnifyCmd
  | .term t, tail => .term t :: tail
  | .app f a, tail => unifyOfPreterm f (unifyOfPreterm a tail)
  | .var i, tail => .ref i :: tail

theorem unifyOfPreterm_append (e : Preterm) (t₁ t₂ : List UnifyCmd) :
    unifyOfPreterm e (t₁ ++ t₂) = unifyOfPreterm e t₁ ++ t₂ := by
  induction e generalizing t₁ t₂ with
  | var _ => rfl
  | term _ => rfl
  | app f a ihf iha =>
      simp only [unifyOfPreterm]
      rw [iha, ihf]

theorem unifyOfPreterm_applyArgs (f : Preterm) (args : List Preterm) (tail : List UnifyCmd) :
    unifyOfPreterm (Preterm.applyArgs f args) tail =
      unifyOfPreterm f (args.flatMap (fun a => unifyOfPreterm a []) ++ tail) := by
  induction args generalizing f tail with
  | nil => rfl
  | cons a as ih =>
      simp only [Preterm.applyArgs, List.flatMap_cons, List.append_assoc]
      rw [ih]
      simp only [unifyOfPreterm]
      rw [← unifyOfPreterm_append]
      simp

theorem unifyOfPreterm_pos (e : Preterm) : 1 ≤ (unifyOfPreterm e []).length := by
  induction e with
  | var _ => simp [unifyOfPreterm]
  | term _ => simp [unifyOfPreterm]
  | app f a ihf _ =>
      simp only [unifyOfPreterm]
      have h := unifyOfPreterm_append f [] (unifyOfPreterm a [])
      simp only [List.nil_append] at h
      rw [h, List.length_append]
      omega

/-- Unification stream for theorem hypotheses in MMB reverse-stack order. -/
def unifyOfHyps : List Preterm → List UnifyCmd
  | [] => []
  | h :: hs => unifyOfHyps hs ++ (.hyp :: unifyOfPreterm h [])

/-- MMB theorem-table entry for a grounded GSLT rule step `premises ⊢ concl`. -/
def dagThmEntry (premises : List Pattern) (concl : Pattern) : ThmEntry :=
  ⟨[], unifyOfPreterm (encodePattern concl) (unifyOfHyps (premises.map encodePattern))⟩

/-- MMB theorem-table entry for a root GSLT claim `⊢ claim` (zero hypotheses). -/
def dagRootEntry (claim : Pattern) : ThmEntry :=
  ⟨[], unifyOfPreterm (encodePattern claim) []⟩

mutual

/-- Relation asserting that MMB store cell `idx` allocates the exact closed GSLT preterm `e`
at sort `s` with empty dependencies. -/
inductive StoreRep (store : List Alloc) : Nat → Preterm → Nat → Prop where
  | app {idx t : Nat} {argSorts : List Nat} {resSort : Nat}
      {argIds : List Nat} {argPreterms : List Preterm} :
      gsltTermSpecs[t]? = some (argSorts, resSort) →
      store[idx]? = some ⟨.app t argIds, ⟨resSort, false, ∅⟩⟩ →
      StoreRepList store argIds argPreterms argSorts →
      StoreRep store idx (Preterm.applyArgs (.term t) argPreterms) resSort

inductive StoreRepList (store : List Alloc) : List Nat → List Preterm → List Nat → Prop where
  | nil : StoreRepList store [] [] []
  | cons {i : Nat} {is : List Nat} {e : Preterm} {es : List Preterm} {s : Nat} {ss : List Nat} :
      StoreRep store i e s → StoreRepList store is es ss →
      StoreRepList store (i :: is) (e :: es) (s :: ss)

end

private theorem getElem?_append_of_some {α : Type} {xs ext : List α} {i : Nat} {a : α}
    (h : xs[i]? = some a) : (xs ++ ext)[i]? = some a := by
  have hlt : i < xs.length := (List.getElem?_eq_some_iff.mp h).1
  rw [List.getElem?_append_left hlt]
  exact h

mutual

theorem StoreRep.mono {store : List Alloc} (ext : List Alloc) :
    ∀ {idx : Nat} {e : Preterm} {s : Nat},
      StoreRep store idx e s → StoreRep (store ++ ext) idx e s
  | _, _, _, .app hsp hget hargs =>
      .app hsp (getElem?_append_of_some hget) (StoreRepList.mono ext hargs)

theorem StoreRepList.mono {store : List Alloc} (ext : List Alloc) :
    ∀ {ids : List Nat} {es : List Preterm} {ss : List Nat},
      StoreRepList store ids es ss → StoreRepList (store ++ ext) ids es ss
  | _, _, _, .nil => .nil
  | _, _, _, .cons hhd htl => .cons (StoreRep.mono ext hhd) (StoreRepList.mono ext htl)

end

theorem StoreRep.typeOf {store : List Alloc} {idx : Nat} {e : Preterm} {s : Nat}
    (h : StoreRep store idx e s) :
    (store[idx]?).map (·.type) = some ⟨s, false, ∅⟩ := by
  cases h with
  | app _ hget _ => simp [hget]

theorem StoreRepList.length_eq {store : List Alloc} :
    ∀ {ids : List Nat} {es : List Preterm} {ss : List Nat},
      StoreRepList store ids es ss → ids.length = ss.length
  | _, _, _, .nil => rfl
  | _, _, _, .cons _ htl => congrArg Nat.succ htl.length_eq

theorem StoreRepList.mapM_typeOf {store : List Alloc} :
    ∀ {ids : List Nat} {es : List Preterm} {ss : List Nat},
      StoreRepList store ids es ss →
      ids.mapM (fun idx => (store[idx]?).map (·.type)) = some (ss.map fun s => ⟨s, false, ∅⟩)
  | _, _, _, .nil => rfl
  | _, _, _, .cons hhd htl => by
      simp [hhd.typeOf, htl.mapM_typeOf]

theorem mmb_run_append (tables : Tables) (mode : Mode) (st : Formats.MMB.State)
    (c₁ c₂ : List ProofCmd) :
    Formats.MMB.run tables mode st (c₁ ++ c₂) =
      (Formats.MMB.run tables mode st c₁).bind (fun st' => Formats.MMB.run tables mode st' c₂) := by
  induction c₁ generalizing st with
  | nil => simp [Formats.MMB.run]
  | cons c cs ih =>
      simp only [List.cons_append, Formats.MMB.run, Bind.bind]
      cases Formats.MMB.step tables mode st c with
      | none => rfl
      | some st1 => exact ih st1

private theorem popExprs_reverse_append (st : Formats.MMB.State) (ids : List Nat)
    (rest : List Elem) :
    ({ st with stack := (ids.map Elem.expr).reverse ++ rest } : Formats.MMB.State).popExprs ids.length =
      some (ids, { st with stack := rest }) := by
  induction ids using List.reverseRecOn generalizing rest with
  | nil => simp [State.popExprs]
  | append_singleton ids last ih =>
      simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
        List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        State.popExprs, State.popExpr, State.pop, Bind.bind, Option.bind, Pure.pure]
      rw [ih rest]

private theorem appDeps_assertion_empty_deps (targets : List ExprType) (ret : ExprType)
    (ss : List Nat) :
    appDeps .assertion targets ret (ss.map fun s => ⟨s, false, ∅⟩) = ∅ := by
  induction ss with
  | nil => rfl
  | cons _ ss ih =>
      simpa [appDeps] using ih

private theorem fits_regular_list (ss : List Nat) :
    ((ss.map fun s => (⟨s, false, ∅⟩ : ExprType)).zip
      (ss.map fun s => (⟨s, false, ∅⟩ : ExprType))).all
        (fun p => p.1.fits p.2) = true := by
  induction ss with
  | nil => rfl
  | cons s ss ih =>
      simp only [List.map_cons, List.zip_cons_cons, List.all_cons, ih, Bool.and_true]
      simp [ExprType.fits]

mutual

/-- Executing `emitMMBPreterm e` on any MMB state over `gsltMMBTerms` appends store entries,
pushes `.expr idx` onto the stack (leaving heap/hyps/counters untouched), and establishes
`StoreRep st'.store idx e s`. -/
theorem emitMMBPreterm_run (tables : Tables) (hterms : tables.terms = gsltMMBTerms) :
    ∀ {s : Nat} {e : Preterm}, GSLTPreterm s e →
      ∀ (st : Formats.MMB.State),
        ∃ ext idx,
          Formats.MMB.run tables .assertion st (emitMMBPreterm e) =
            some { st with store := st.store ++ ext, stack := .expr idx :: st.stack } ∧
          StoreRep (st.store ++ ext) idx e s
  | _, _, .app (t := t) (argSorts := argSorts) (resSort := resSort) (args := args) hsp hargs, st => by
      rw [emitMMBPreterm_applyArgs, mmb_run_append]
      obtain ⟨ext1, ids, hrun1, hrep1⟩ := emitMMBPreterms_run tables hterms hargs st
      rw [hrun1, Option.bind_some]
      have htermEntry : tables.terms[t]? = some (mkRegularTermEntry argSorts resSort) := by
        rw [hterms, gsltMMBTerms, List.getElem?_map, hsp]; rfl
      have hlen : ids.length = (mkRegularTermEntry argSorts resSort).args.length := by
        simp [mkRegularTermEntry, hrep1.length_eq]
      have hpop : ({ st with store := st.store ++ ext1, stack := (ids.map Elem.expr).reverse ++ st.stack } : Formats.MMB.State).popExprs
          (mkRegularTermEntry argSorts resSort).args.length =
          some (ids, { st with store := st.store ++ ext1 }) := by
        simpa [hlen] using popExprs_reverse_append { st with store := st.store ++ ext1 } ids st.stack
      have htypes : ids.mapM ({ st with store := st.store ++ ext1 } : Formats.MMB.State).typeOf =
          some (argSorts.map fun s => ⟨s, false, ∅⟩) := hrep1.mapM_typeOf
      have hfits : ((argSorts.map fun s => (⟨s, false, ∅⟩ : ExprType)).zip
          (mkRegularTermEntry argSorts resSort).args).all (fun p => p.1.fits p.2) = true :=
        fits_regular_list argSorts
      have hdeps := appDeps_assertion_empty_deps (mkRegularTermEntry argSorts resSort).args
        (mkRegularTermEntry argSorts resSort).ret argSorts
      let newAlloc : Alloc := ⟨.app t ids, ⟨resSort, false, ∅⟩⟩
      let idx := (st.store ++ ext1).length
      have hstep : Formats.MMB.step tables .assertion
          { st with store := st.store ++ ext1, stack := (ids.map Elem.expr).reverse ++ st.stack }
          (.term t) =
          some { st with store := st.store ++ (ext1 ++ [newAlloc]), stack := .expr idx :: st.stack } := by
        unfold Formats.MMB.step stepTerm
        dsimp only [Bind.bind, Option.bind, Pure.pure]
        rw [htermEntry]
        dsimp only
        rw [hpop]
        dsimp only
        rw [htypes]
        dsimp only
        rw [hfits]
        simp only [↓reduceIte, Bool.false_eq_true, State.alloc, State.push,
          List.append_assoc, newAlloc, idx]
        rw [hdeps]
        rfl
      refine ⟨ext1 ++ [newAlloc], idx, ?_, ?_⟩
      · simp [Formats.MMB.run, hstep]
      · have hgetNew : (st.store ++ (ext1 ++ [newAlloc]))[idx]? = some newAlloc := by
          rw [← List.append_assoc]
          simp [idx]
        have hrep2 : StoreRepList (st.store ++ (ext1 ++ [newAlloc])) ids args argSorts := by
          rw [← List.append_assoc]
          exact StoreRepList.mono [newAlloc] hrep1
        exact .app hsp hgetNew hrep2

theorem emitMMBPreterms_run (tables : Tables) (hterms : tables.terms = gsltMMBTerms) :
    ∀ {ss : List Nat} {es : List Preterm}, GSLTPreterms ss es →
      ∀ (st : Formats.MMB.State),
        ∃ ext ids,
          Formats.MMB.run tables .assertion st (es.flatMap emitMMBPreterm) =
            some { st with store := st.store ++ ext, stack := (ids.map Elem.expr).reverse ++ st.stack } ∧
          StoreRepList (st.store ++ ext) ids es ss
  | _, _, .nil, st => ⟨[], [], by simp [Formats.MMB.run], .nil⟩
  | _, _, .cons hhd htl, st => by
      simp only [List.flatMap_cons]
      rw [mmb_run_append]
      obtain ⟨ext1, i, hrun1, hrep1⟩ := emitMMBPreterm_run tables hterms hhd st
      rw [hrun1, Option.bind_some]
      obtain ⟨ext2, is, hrun2, hrep2⟩ :=
        emitMMBPreterms_run tables hterms htl { st with store := st.store ++ ext1, stack := .expr i :: st.stack }
      refine ⟨ext1 ++ ext2, i :: is, ?_, ?_⟩
      · simpa [List.append_assoc] using hrun2
      · rw [← List.append_assoc]
        exact .cons (StoreRep.mono ext2 hrep1) (by simpa [List.append_assoc] using hrep2)

end

mutual

/-- Unifying any allocated `StoreRep` expression consumes its `unifyOfPreterm` prefix cleanly
across all unification modes. -/
theorem unifyRun_of_storeRep {store : List Alloc} (mode : UMode) :
    ∀ {idx : Nat} {e : Preterm} {s : Nat}, StoreRep store idx e s →
      ∀ (restStack : List Nat) (heap : List (Nat × Bool)) (main : List Elem) (hyps : List Nat)
        (tail : List UnifyCmd),
        unifyRun store mode ⟨idx :: restStack, heap, main, hyps⟩ (unifyOfPreterm e tail) =
          unifyRun store mode ⟨restStack, heap, main, hyps⟩ tail
  | idx, _, _, .app (t := t) (argIds := argIds) (argPreterms := argPreterms) _ hget hargs,
      restStack, heap, main, hyps, tail => by
      rw [unifyOfPreterm_applyArgs]
      simp only [unifyOfPreterm, unifyRun, unifyStep, unifyTerm, hget, ↓reduceIte,
        Bind.bind, Option.bind]
      exact unifyRun_of_storeRepList mode hargs restStack heap main hyps tail

theorem unifyRun_of_storeRepList {store : List Alloc} (mode : UMode) :
    ∀ {ids : List Nat} {es : List Preterm} {ss : List Nat}, StoreRepList store ids es ss →
      ∀ (restStack : List Nat) (heap : List (Nat × Bool)) (main : List Elem) (hyps : List Nat)
        (tail : List UnifyCmd),
        unifyRun store mode ⟨ids ++ restStack, heap, main, hyps⟩
            (es.flatMap (fun a => unifyOfPreterm a []) ++ tail) =
          unifyRun store mode ⟨restStack, heap, main, hyps⟩ tail
  | _, _, _, .nil, _, _, _, _, _ => rfl
  | _, _, _, .cons hhd htl, restStack, heap, main, hyps, tail => by
      simp only [List.cons_append, List.flatMap_cons, List.append_assoc]
      rw [← unifyOfPreterm_append, List.nil_append]
      rw [unifyRun_of_storeRep mode hhd]
      exact unifyRun_of_storeRepList mode htl restStack heap main hyps tail

end

theorem unifyRun_of_unifyOfHyps {store : List Alloc} :
    ∀ {ids : List Nat} {es : List Preterm},
      List.Forall₂ (fun i e => StoreRep store i e patSort) ids es →
      ∀ (heap : List (Nat × Bool)) (restMain : List Elem) (hyps : List Nat) (tail : List UnifyCmd),
        unifyRun store .apply ⟨[], heap, (ids.map Elem.proof).reverse ++ restMain, hyps⟩
            (unifyOfHyps es ++ tail) =
          unifyRun store .apply ⟨[], heap, restMain, hyps⟩ tail
  | _, _, .nil, _, _, _, _ => rfl
  | _, _, .cons hhd htl, heap, restMain, hyps, tail => by
      simp only [unifyOfHyps, List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
      rw [unifyRun_of_unifyOfHyps htl heap (.proof _ :: restMain) hyps (.hyp :: unifyOfPreterm _ [] ++ tail)]
      simp only [List.cons_append, unifyRun, unifyStep, Bind.bind, Option.bind]
      rw [← unifyOfPreterm_append, List.nil_append]
      exact unifyRun_of_storeRep .apply hhd [] heap restMain hyps tail

/-! ### Decoding `unifyOfPreterm` & `unifyOfHyps` back into `Statements.theoremDecl` -/

mutual

theorem decodeExpr_unifyOfPreterm :
    ∀ {s : Nat} {e : Preterm}, GSLTPreterm s e →
      ∀ (fuel : Nat), 2 * (unifyOfPreterm e []).length ≤ fuel →
        ∀ (st : Statements.Decoding) (tail : List UnifyCmd),
          Statements.decodeExpr (Statements.arityOf gsltMMBTerms) 0 fuel st (unifyOfPreterm e tail) =
            some (e, st, tail)
  | _, _, .app (t := t) (argSorts := argSorts) (resSort := resSort) (args := args) hsp hargs,
      fuel, hfuel, st, tail => by
      have hlen : (unifyOfPreterm (Preterm.applyArgs (.term t) args) []).length =
          1 + (args.flatMap (fun a => unifyOfPreterm a [])).length := by
        rw [unifyOfPreterm_applyArgs]; simp [unifyOfPreterm]; omega
      have hfuel' : 2 * (args.flatMap (fun a => unifyOfPreterm a [])).length + 2 ≤ fuel := by
        omega
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ fuel by omega)
      have harity : Statements.arityOf gsltMMBTerms t = some argSorts.length := by
        simp [Statements.arityOf, gsltMMBTerms, hsp, mkRegularTermEntry]
      rw [unifyOfPreterm_applyArgs]
      simp only [unifyOfPreterm, Statements.decodeExpr, harity, Option.bind_some, Bind.bind, Pure.pure]
      rw [decodeExprs_unifyOfPreterms hargs f' (by omega) st tail]
      rfl

theorem decodeExprs_unifyOfPreterms :
    ∀ {ss : List Nat} {es : List Preterm}, GSLTPreterms ss es →
      ∀ (fuel : Nat), 2 * (es.flatMap (fun a => unifyOfPreterm a [])).length + 1 ≤ fuel →
        ∀ (st : Statements.Decoding) (tail : List UnifyCmd),
          Statements.decodeExprs (Statements.arityOf gsltMMBTerms) 0 fuel ss.length st
              (es.flatMap (fun a => unifyOfPreterm a []) ++ tail) =
            some (es, st, tail)
  | _, _, .nil, _, _, _, _ => by simp [Statements.decodeExprs]
  | _, _, .cons (e := e) (es := es) hhd htl, fuel, hfuel, st, tail => by
      have hpos : 1 ≤ (unifyOfPreterm e []).length := unifyOfPreterm_pos e
      simp only [List.flatMap_cons, List.length_append] at hfuel
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ fuel by omega)
      simp only [List.length_cons, List.flatMap_cons, List.append_assoc, Statements.decodeExprs,
        Bind.bind, Option.bind, Pure.pure]
      rw [← unifyOfPreterm_append, List.nil_append]
      rw [decodeExpr_unifyOfPreterm hhd f' (by omega) st _]
      dsimp only
      rw [decodeExprs_unifyOfPreterms htl f' (by omega) st tail]

end

private theorem unifyOfHyps_append_singleton (es : List Preterm) (e : Preterm) :
    unifyOfHyps (es ++ [e]) = .hyp :: unifyOfPreterm e (unifyOfHyps es) := by
  induction es with
  | nil => simp [unifyOfHyps]
  | cons hd tl ih =>
      simp only [List.cons_append, unifyOfHyps, ih, List.cons_append]
      rw [← unifyOfPreterm_append]

theorem decodeHyps_unifyOfHyps :
    ∀ {es : List Preterm}, (∀ e ∈ es, GSLTPreterm patSort e) →
      ∀ (fuel : Nat), 2 * (unifyOfHyps es).length + 1 ≤ fuel →
        ∀ (slots : List (Option Preterm)),
          Statements.decodeHyps (Statements.arityOf gsltMMBTerms) 0 fuel ⟨slots, []⟩ (unifyOfHyps es) =
            some es := by
  intro es
  induction es using List.reverseRecOn with
  | nil =>
      intro _ _ _ _
      simp [unifyOfHyps, Statements.decodeHyps]
  | append_singleton es e ih =>
      intro hall fuel hfuel slots
      have he : GSLTPreterm patSort e := hall e (by simp)
      have hes : ∀ x ∈ es, GSLTPreterm patSort x := fun x mx => hall x (by simp [mx])
      rw [unifyOfHyps_append_singleton] at hfuel ⊢
      have hlen : (.hyp :: unifyOfPreterm e (unifyOfHyps es)).length =
          1 + (unifyOfPreterm e []).length + (unifyOfHyps es).length := by
        have ha := unifyOfPreterm_append e [] (unifyOfHyps es)
        simp only [List.nil_append] at ha
        rw [ha, List.length_cons, List.length_append]
        omega
      have hpos : 1 ≤ (unifyOfPreterm e []).length := unifyOfPreterm_pos e
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ fuel by omega)
      simp only [Statements.decodeHyps, Bind.bind, Option.bind, Pure.pure]
      rw [decodeExpr_unifyOfPreterm he f' (by omega) ⟨slots, []⟩ (unifyOfHyps es)]
      simp only [ne_eq, not_true_eq_false, ↓reduceIte]
      rw [ih hes f' (by omega) slots]

/-- Every grounded `dagThmEntry ps c` decodes via `Statements.theoremDecl` to the exact
closed MM0 kernel `TheoremDecl` `⟨[], ps.map encodePattern, encodePattern c⟩`. -/
theorem theoremDecl_dagThmEntry (ps : List Pattern) (c : Pattern) :
    Statements.theoremDecl gsltMMBTerms (dagThmEntry ps c) =
      some ⟨[], ps.map encodePattern, encodePattern c⟩ := by
  unfold Statements.theoremDecl dagThmEntry
  simp only [List.length_nil, Statements.initial, List.range_zero, List.map_nil,
    Statements.context, Bind.bind, Option.bind, Pure.pure]
  have huLen : (unifyOfPreterm (encodePattern c) (unifyOfHyps (ps.map encodePattern))).length =
      (unifyOfPreterm (encodePattern c) []).length + (unifyOfHyps (ps.map encodePattern)).length := by
    have ha := unifyOfPreterm_append (encodePattern c) [] (unifyOfHyps (ps.map encodePattern))
    simp only [List.nil_append] at ha
    rw [ha, List.length_append]
  rw [decodeExpr_unifyOfPreterm (encodePattern_gsltPreterm c) _ (by omega) ⟨[], []⟩ _]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  rw [decodeHyps_unifyOfHyps
    (fun e me => by rcases List.mem_map.mp me with ⟨p, _, rfl⟩; exact encodePattern_gsltPreterm p)
    _ (by omega) []]

theorem theoremDecl_dagRootEntry (c : Pattern) :
    Statements.theoremDecl gsltMMBTerms (dagRootEntry c) =
      some ⟨[], [], encodePattern c⟩ := by
  simpa [dagRootEntry, dagThmEntry, unifyOfHyps] using theoremDecl_dagThmEntry [] c

/-! ### DAG representation of shared GSLT Q-DAG rows and `KernelDeclarations` bridge -/

/-- A single topological node recovered from a shared GSLT Q-DAG `Layout.Row` stream. -/
structure GSLTDagNode where
  inst : RuleInstance
  premises : List Nat
  claim : Pattern

/-- Well-formedness of a topological DAG node list over a validated GSLT calculus:
every node `i` only cites earlier premises `p < i` and satisfies `checkNode`. -/
def ValidGSLTDag (definition : ValidatedCalculusLanguageDef) (nodes : List GSLTDagNode) : Prop :=
  ∀ (i : Nat) (nd : GSLTDagNode), nodes[i]? = some nd →
    (∀ p ∈ nd.premises, p < i) ∧
    checkNode definition nd.inst (nd.premises.filterMap fun p => (nodes[p]?).map (·.claim)) nd.claim = true

/-- Premise claims of a DAG node read from `nodes`. -/
def dagNodePremises (nodes : List GSLTDagNode) (nd : GSLTDagNode) : List Pattern :=
  nd.premises.filterMap fun p => (nodes[p]?).map (·.claim)

/-- MMB tables for a verified GSLT Q-DAG: fixed 7 sorts, fixed 21 GSLT pattern constructors,
and one grounded MMB theorem entry per DAG node (zero ambient axioms). -/
def gsltDagTables (nodes : List GSLTDagNode) : Tables where
  sorts := gsltMMBSorts
  terms := gsltMMBTerms
  thms := nodes.map fun nd => dagThmEntry (dagNodePremises nodes nd) nd.claim

/-- Kernel theorem signature matching `gsltDagTables nodes`. -/
def dagTheoremSignature (nodes : List GSLTDagNode) : TheoremSignature := fun i =>
  (nodes[i]?).map fun nd =>
    ⟨[], (dagNodePremises nodes nd).map encodePattern, encodePattern nd.claim⟩

/-- `gsltDagTables nodes` satisfies `MeTTa.ExecutedSoundness.KernelDeclarations` with
zero definitions and exact agreement on every term and DAG theorem entry. -/
theorem gsltDagTables_kernelDeclarations (nodes : List GSLTDagNode) :
    MeTTa.ExecutedSoundness.KernelDeclarations gsltTermSignature (fun _ => none)
      (dagTheoremSignature nodes) (gsltDagTables nodes) where
  terms term entry found := by
    simp only [gsltDagTables, gsltMMBTerms, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨spec, hsp, rfl⟩ := found
    refine ⟨mkRegularTermDecl spec.1 spec.2, none, ?_, ?_⟩
    · simp only [Statements.termDecl, mkRegularTermEntry, mkRegularTermDecl, Statements.context,
        Statements.boundPositions, Pure.pure]
      have hfilt : ∀ (ss : List Nat) (k : Nat),
          ((ss.map fun s => (⟨s, false, ∅⟩ : ExprType)).zipIdx k).filter (·.1.bound) = [] := by
        intro ss
        induction ss with
        | nil => intro _; rfl
        | cons _ _ ih => intro k; simp [ih (k + 1)]
      simp only [hfilt spec.1 0, List.map_nil, List.map_map, Function.comp_def, Statements.binder,
        Bool.false_eq_true, ↓reduceIte, Finset.image_empty]
    · simp [gsltTermSignature, hsp]
  definitions term entry commands found valued := by
    simp only [gsltDagTables, gsltMMBTerms, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨spec, _, rfl⟩ := found
    simp [mkRegularTermEntry] at valued
  theorems index entry found := by
    simp only [gsltDagTables, List.getElem?_map, Option.map_eq_some_iff] at found
    obtain ⟨nd, hnd, rfl⟩ := found
    refine ⟨⟨[], (dagNodePremises nodes nd).map encodePattern, encodePattern nd.claim⟩,
      theoremDecl_dagThmEntry _ _, ?_⟩
    simp [dagTheoremSignature, hnd]
  arities term declaration found := by
    simp only [gsltTermSignature, Option.map_eq_some_iff] at found
    obtain ⟨spec, hsp, rfl⟩ := found
    simp [Statements.arityOf, gsltDagTables, gsltMMBTerms, hsp, mkRegularTermEntry, mkRegularTermDecl]

/-- Soundness of the DAG MMB theorem signature into GSLT provability in ANY MM0 context
(dropping unused MMB dummy binders cleanly). -/
theorem dagTheoremSignature_derives_sound {definition : ValidatedCalculusLanguageDef}
    {nodes : List GSLTDagNode} (hvalid : ValidGSLTDag definition nodes) {ctx : Context}
    {e : Preterm}
    (h : Kernel.Derives gsltTermSignature (fun _ => none) (dagTheoremSignature nodes) ctx [] e) :
    ∀ pat : Pattern, e = encodePattern pat → (GSLTCalculus.signature definition).Provable pat := by
  induction h using Kernel.Derives.rec
      (motive_2 := fun es _ =>
        ∀ x ∈ es, ∀ pat : Pattern, x = encodePattern pat →
          (GSLTCalculus.signature definition).Provable pat) with
  | hypothesis m => cases m
  | conversion hconv _ ih =>
      intro pat he
      have hsame := Converts.eq_of_no_definitions (fun _ => rfl) hconv
      exact ih pat (hsame.trans he)
  | @theoremApp idx decl args inst hknown hinst _ ih =>
      intro pat he
      simp only [dagTheoremSignature, Option.map_eq_some_iff] at hknown
      obtain ⟨nd, hnd, rfl⟩ := hknown
      have hlen : args.length = 0 := hinst.admissible.length_eq
      cases args with
      | cons _ _ => simp at hlen
      | nil =>
          have hinst0 : TheoremDecl.Instantiates gsltTermSignature ctx
              ⟨[], (dagNodePremises nodes nd).map encodePattern, encodePattern nd.claim⟩ []
              ⟨(dagNodePremises nodes nd).map encodePattern, encodePattern nd.claim⟩ :=
            { admissible := ⟨.nil, fun _ hm => by cases hm⟩
              hypotheses := by
                induction (dagNodePremises nodes nd) with
                | nil => exact .nil
                | cons p ps ihp => exact .cons (encodePattern_substitutes _ p) ihp
              conclusion := encodePattern_substitutes _ nd.claim }
          obtain rfl := hinst.deterministic hinst0
          have hpatEq : nd.claim = pat := encodePattern_injective he
          subst hpatEq
          have happ : RuleApplication definition nd.inst (dagNodePremises nodes nd) nd.claim :=
            G1_checkNode_iff_application.mp (hvalid idx nd hnd).2
          have hprems : ∀ p ∈ dagNodePremises nodes nd,
              (GSLTCalculus.signature definition).Provable p := fun p mp =>
            ih (encodePattern p) (List.mem_map.mpr ⟨p, mp, rfl⟩) p rfl
          have hdList : ∀ ps : List Pattern,
              (∀ p ∈ ps, (GSLTCalculus.signature definition).Provable p) →
              Nonempty (DerivationList definition ps) := by
            intro ps
            induction ps with
            | nil => intro _; exact ⟨.nil⟩
            | cons p ps ihps =>
                intro hp
                obtain ⟨dp⟩ := (GSLTCalculus.provable_iff definition p).mp (hp p List.mem_cons_self)
                obtain ⟨dps⟩ := ihps (fun q mq => hp q (List.mem_cons_of_mem _ mq))
                exact ⟨.cons dp dps⟩
          obtain ⟨dps⟩ := hdList (dagNodePremises nodes nd) hprems
          exact (GSLTCalculus.provable_iff definition nd.claim).mpr ⟨.byRule nd.inst happ dps⟩
  | nil => rename_i _ m _ _; cases m
  | cons _ _ ih1 ih2 =>
      rename_i x mx pat' hx'
      rcases List.mem_cons.mp mx with rfl | mrest
      · exact ih1 pat' hx'
      · exact ih2 x mrest pat' hx'

/-- Any MMB stream accepted by `Systems.MM0.streamChecker (gsltDagTables nodes)` (or by
`Systems.MM0Proofs.running`) for `dagRootEntry claim` proves `claim` in `GSLTCalculus`! -/
theorem dag_stream_sound {definition : ValidatedCalculusLanguageDef}
    {nodes : List GSLTDagNode} (hvalid : ValidGSLTDag definition nodes)
    {claim : Pattern} {stream : List ProofCmd}
    (accepted : (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry claim) stream = true) :
    (GSLTCalculus.signature definition).Provable claim := by
  have hclaim := Systems.MM0.streamChecker_sound (gsltDagTables_kernelDeclarations nodes)
    (dagRootEntry claim) stream accepted ⟨[], [], encodePattern claim⟩ (theoremDecl_dagRootEntry claim)
  obtain ⟨dummies, hprov⟩ := hclaim
  have hder := (Systems.MM0.provable_iff _ _).mp hprov
  exact dagTheoremSignature_derives_sound hvalid hder claim rfl

/-! ### Converting ANY accepted shared Q-DAG `Layout.Row` stream into a topological `GSLTDagNode` list -/

/-- Replay shared Q-DAG rows over `Store S Nat` (tracking node IDs across `TAKE`/`KEEP`/`BORROW`/`SAVE`)
to extract the exact topological DAG without unfolding shared subproofs. -/
def rowsToDagAux {S : Type} [DecidableEq S] (definition : ValidatedCalculusLanguageDef) :
    Store S Nat → List GSLTDagNode → List (ProofRow S) → Option (Store S Nat × List GSLTDagNode)
  | idxStore, nodes, [] => some (idxStore, nodes)
  | idxStore, nodes, r :: rs => do
      let (ids, idxStore') ← idxStore.fetch r.args
      let premClaims ← ids.mapM fun i => (nodes[i]?).map (·.claim)
      if checkNode definition r.op premClaims r.claim then
        let newId := nodes.length
        rowsToDagAux definition (idxStore'.write r.out newId)
          (nodes ++ [⟨r.op, ids, r.claim⟩]) rs
      else none

/-- Total fan-in (sum of premise list lengths) across a DAG node list. -/
def totalNodeFanIn (nodes : List GSLTDagNode) : Nat :=
  (nodes.map fun nd => nd.premises.length).sum

/-- Total postorder preterm emission size across all distinct DAG nodes (counted ONCE per node). -/
def totalClaimEmitSize (nodes : List GSLTDagNode) : Nat :=
  (nodes.map fun nd => (emitMMBPreterm (encodePattern nd.claim)).length).sum

private theorem store_map_claim_ext {S : Type} [DecidableEq S]
    (m : Store S Nat) (nodes : List GSLTDagNode) (nd : GSLTDagNode)
    (hbound : ∀ i, (∃ s, i ∈ m.stack s) ∨ (∃ s k, Bank.lookup (m.bank s) k = some i) → i < nodes.length) :
    m.map (fun i => ((nodes ++ [nd])[i]?.map (·.claim)).getD (.bvar 0)) =
      m.map (fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) := by
  have hfn : ∀ i, i < nodes.length →
      (((nodes ++ [nd])[i]?.map (·.claim)).getD (.bvar 0)) =
        (((nodes[i]?).map (·.claim)).getD (.bvar 0)) := by
    intro i hi
    rw [List.getElem?_append_left hi]
  cases m with
  | mk st bk =>
      simp only [Store.map, Store.mk.injEq]
      constructor
      · funext s
        apply List.map_congr_left
        intro i hi
        exact hfn i (hbound i (.inl ⟨s, hi⟩))
      · funext s
        simp only [Bank.map]
        apply List.map_congr_left
        intro opt hopt
        cases opt with
        | none => rfl
        | some i =>
            have hk : ∃ k, Bank.lookup (bk s) k = some i := by
              obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hopt
              exact ⟨k, by simp [Bank.lookup, List.getElem?_eq_getElem hk, hget]⟩
            exact congrArg some (hfn i (hbound i (.inr ⟨s, hk⟩)))

private theorem store_read_bound {S : Type} [DecidableEq S]
    {m u : Store S Nat} {p : Port S} {i n : Nat}
    (hb : ∀ j, (∃ s, j ∈ m.stack s) ∨ (∃ s k, Bank.lookup (m.bank s) k = some j) → j < n)
    (hr : m.read p = some (i, u)) :
    i < n ∧ ∀ j, (∃ s, j ∈ u.stack s) ∨ (∃ s k, Bank.lookup (u.bank s) k = some j) → j < n := by
  rcases p with ⟨s, act⟩
  cases act with
  | pop =>
      simp only [Store.read] at hr
      cases hst : m.stack s with
      | nil => simp [hst] at hr
      | cons x xs =>
          simp only [hst, Option.some.injEq, Prod.mk.injEq] at hr
          obtain ⟨rfl, rfl⟩ := hr
          refine ⟨hb x (.inl ⟨s, by simp [hst]⟩), fun j hj => ?_⟩
          rcases hj with ⟨q, hq⟩ | ⟨q, k, hq⟩
          · by_cases hqs : q = s
            · subst hqs; simp only [Store.setStack, ↓reduceIte] at hq
              exact hb j (.inl ⟨q, by simp [hst, hq]⟩)
            · simp only [Store.setStack, hqs, ↓reduceIte] at hq
              exact hb j (.inl ⟨q, hq⟩)
          · exact hb j (.inr ⟨q, k, hq⟩)
  | borrow =>
      simp only [Store.read, Option.map_eq_some_iff] at hr
      obtain ⟨x, hx, heq⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hb x (.inl ⟨s, List.mem_of_head? hx⟩), hb⟩
  | keep k =>
      simp only [Store.read, Option.map_eq_some_iff] at hr
      obtain ⟨x, hx, heq⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨hb x (.inr ⟨s, k, hx⟩), hb⟩
  | take k =>
      simp only [Store.read, Option.map_eq_some_iff] at hr
      obtain ⟨x, hx, heq⟩ := hr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      refine ⟨hb x (.inr ⟨s, k, hx⟩), fun j hj => ?_⟩
      rcases hj with ⟨q, hq⟩ | ⟨q, k', hq⟩
      · exact hb j (.inl ⟨q, hq⟩)
      · by_cases hqs : q = s
        · subst hqs; simp only [Store.setBank, ↓reduceIte] at hq
          by_cases hk : k = k'
          · subst hk; rw [Bank.released] at hq; cases hq
          · simp only [Bank.lookup, Bank.release, List.getElem?_set_ne hk] at hq
            exact hb j (.inr ⟨q, k', hq⟩)
        · simp only [Store.setBank, hqs, ↓reduceIte] at hq
          exact hb j (.inr ⟨q, k', hq⟩)

private theorem store_fetch_bound {S : Type} [DecidableEq S]
    {m u : Store S Nat} {ps : List (Port S)} {ids : List Nat} {n : Nat}
    (hb : ∀ j, (∃ s, j ∈ m.stack s) ∨ (∃ s k, Bank.lookup (m.bank s) k = some j) → j < n)
    (hf : m.fetch ps = some (ids, u)) :
    (∀ i ∈ ids, i < n) ∧
    ∀ j, (∃ s, j ∈ u.stack s) ∨ (∃ s k, Bank.lookup (u.bank s) k = some j) → j < n := by
  induction ps generalizing m ids with
  | nil =>
      simp only [Store.fetch, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨rfl, rfl⟩ := hf
      exact ⟨(fun _ h => by cases h), hb⟩
  | cons p ps ih =>
      simp only [Store.fetch, Bind.bind, Option.bind, Pure.pure] at hf
      cases hr : m.read p with
      | none => simp [hr] at hf
      | some pair =>
          rcases pair with ⟨i, m1⟩
          simp only [hr] at hf
          cases hf2 : m1.fetch ps with
          | none => simp [hf2] at hf
          | some pair2 =>
              rcases pair2 with ⟨rest, u'⟩
              simp only [hf2, Option.some.injEq, Prod.mk.injEq] at hf
              obtain ⟨rfl, rfl⟩ := hf
              have ⟨hi, hb1⟩ := store_read_bound hb hr
              have ⟨hrest, hbu⟩ := ih hb1 hf2
              refine ⟨fun x mx => ?_, hbu⟩
              rcases List.mem_cons.mp mx with rfl | mtl
              · exact hi
              · exact hrest x mtl

private theorem store_write_bound {S : Type} [DecidableEq S]
    {m : Store S Nat} {t : Target S} {n : Nat}
    (hb : ∀ j, (∃ s, j ∈ m.stack s) ∨ (∃ s k, Bank.lookup (m.bank s) k = some j) → j < n) :
    ∀ j, (∃ s, j ∈ (m.write t n).stack s) ∨ (∃ s k, Bank.lookup ((m.write t n).bank s) k = some j) →
      j < n + 1 := by
  rcases t with ⟨s, act⟩
  intro j hj
  cases act with
  | push =>
      rcases hj with ⟨q, hq⟩ | ⟨q, k, hq⟩
      · by_cases hqs : q = s
        · subst hqs; simp only [Store.write, Store.setStack, ↓reduceIte, List.mem_cons] at hq
          rcases hq with rfl | htl
          · omega
          · exact Nat.lt_succ_of_lt (hb j (.inl ⟨q, htl⟩))
        · simp only [Store.write, Store.setStack, hqs, ↓reduceIte] at hq
          exact Nat.lt_succ_of_lt (hb j (.inl ⟨q, hq⟩))
      · exact Nat.lt_succ_of_lt (hb j (.inr ⟨q, k, hq⟩))
  | save =>
      rcases hj with ⟨q, hq⟩ | ⟨q, k, hq⟩
      · exact Nat.lt_succ_of_lt (hb j (.inl ⟨q, hq⟩))
      · by_cases hqs : q = s
        · subst hqs; simp only [Store.write, Store.setBank, ↓reduceIte] at hq
          have hmem : some j ∈ Bank.save n (m.bank q) := by
            unfold Bank.lookup at hq
            cases hg : (Bank.save n (m.bank q))[k]? with
            | none => simp [hg] at hq
            | some o =>
                simp only [hg, Option.join_some] at hq
                subst hq
                exact List.mem_of_getElem? hg
          have hsaveMem : ∀ (b : Bank Nat) (v : Nat) (x : Option Nat),
              x ∈ Bank.save v b → x = some v ∨ x ∈ b := by
            intro b v
            induction b with
            | nil => intro x hx; simp [Bank.save] at hx; exact .inl hx
            | cons o bs ih =>
                cases o with
                | none =>
                    intro x hx; simp only [Bank.save, List.mem_cons] at hx
                    rcases hx with rfl | htl
                    · exact .inl rfl
                    · exact .inr (List.mem_cons_of_mem _ htl)
                | some y =>
                    intro x hx; simp only [Bank.save, List.mem_cons] at hx
                    rcases hx with rfl | htl
                    · exact .inr List.mem_cons_self
                    · rcases ih x htl with rfl | hbm
                      · exact .inl rfl
                      · exact .inr (List.mem_cons_of_mem _ hbm)
          rcases hsaveMem (m.bank q) n (some j) hmem with hEq | hbm
          · obtain rfl := Option.some.inj hEq; omega
          · obtain ⟨k0, hk0, hget⟩ := List.mem_iff_getElem.mp hbm
            exact Nat.lt_succ_of_lt (hb j (.inr ⟨q, k0, by simp [Bank.lookup, List.getElem?_eq_getElem hk0, hget]⟩))
        · simp only [Store.write, Store.setBank, hqs, ↓reduceIte] at hq
          exact Nat.lt_succ_of_lt (hb j (.inr ⟨q, k, hq⟩))
  | discard =>
      exact Nat.lt_succ_of_lt (hb j hj)

private theorem mapM_getClaim_eq_map {nodes : List GSLTDagNode} {ids : List Nat}
    (hb : ∀ i ∈ ids, i < nodes.length) :
    ids.mapM (fun i => (nodes[i]?).map (·.claim)) =
      some (ids.map fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
      have hi : i < nodes.length := hb i List.mem_cons_self
      have htl := ih (fun j mj => hb j (List.mem_cons_of_mem _ mj))
      simp only [List.mapM_cons, List.getElem?_eq_getElem hi, Option.map_some, Option.bind_some,
        Option.getD_some, List.map_cons, Bind.bind, Pure.pure]
      rw [htl]
      rfl

private theorem filterMap_getClaim_eq_map {nodes : List GSLTDagNode} {ids : List Nat}
    (hb : ∀ i ∈ ids, i < nodes.length) :
    ids.filterMap (fun i => (nodes[i]?).map (·.claim)) =
      ids.map (fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) := by
  induction ids with
  | nil => rfl
  | cons i ids ih =>
      have hi : i < nodes.length := hb i List.mem_cons_self
      simp [List.getElem?_eq_getElem hi, ih (fun j mj => hb j (List.mem_cons_of_mem _ mj))]

private theorem validGSLTDag_snoc {definition : ValidatedCalculusLanguageDef}
    {nodes : List GSLTDagNode} {nd : GSLTDagNode}
    (hv : ValidGSLTDag definition nodes)
    (hb : ∀ p ∈ nd.premises, p < nodes.length)
    (hc : checkNode definition nd.inst (dagNodePremises nodes nd) nd.claim = true) :
    ValidGSLTDag definition (nodes ++ [nd]) := by
  intro i x hx
  by_cases hi : i < nodes.length
  · rw [List.getElem?_append_left hi] at hx
    have ⟨hp, hchk⟩ := hv i x hx
    refine ⟨hp, ?_⟩
    have hfilt : (x.premises.filterMap fun p => ((nodes ++ [nd])[p]?).map (·.claim)) =
        (x.premises.filterMap fun p => (nodes[p]?).map (·.claim)) := by
      apply List.filterMap_congr
      intro p mp
      rw [List.getElem?_append_left (Nat.lt_trans (hp p mp) hi)]
    rw [hfilt]
    exact hchk
  · have hlt : i < (nodes ++ [nd]).length := (List.getElem?_eq_some_iff.mp hx).1
    have heq : i = nodes.length := by simp at hlt; omega
    subst heq
    rw [List.getElem?_append_right (Nat.le_refl _)] at hx
    simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hx
    subst hx
    refine ⟨hb, ?_⟩
    have hfilt : (nd.premises.filterMap fun p => ((nodes ++ [nd])[p]?).map (·.claim)) =
        dagNodePremises nodes nd := by
      unfold dagNodePremises
      apply List.filterMap_congr
      intro p mp
      rw [List.getElem?_append_left (hb p mp)]
    rw [hfilt]
    exact hc

/-- Exact simulation linking `Layout.run (ruleWitness definition)` to `rowsToDagAux`. -/
theorem rowsToDagAux_of_layoutRun {S : Type} [DecidableEq S]
    (definition : ValidatedCalculusLanguageDef)
    (rows : List (ProofRow S)) (idxStore : Store S Nat) (nodes : List GSLTDagNode)
    (hvalid : ValidGSLTDag definition nodes)
    (hbound : ∀ i, (∃ s, i ∈ idxStore.stack s) ∨ (∃ s k, Bank.lookup (idxStore.bank s) k = some i) →
      i < nodes.length)
    {mFinal : Store S Pattern}
    (hrun : Layout.run (ruleWitness definition)
      (idxStore.map fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) rows = some mFinal) :
    ∃ idxFinal nodesFinal,
      rowsToDagAux definition idxStore nodes rows = some (idxFinal, nodesFinal) ∧
      nodesFinal.length = nodes.length + rows.length ∧
      totalNodeFanIn nodesFinal = totalNodeFanIn nodes + totalPortReads rows ∧
      ValidGSLTDag definition nodesFinal ∧
      (∀ i, (∃ s, i ∈ idxFinal.stack s) ∨ (∃ s k, Bank.lookup (idxFinal.bank s) k = some i) →
        i < nodesFinal.length) ∧
      mFinal = idxFinal.map (fun i => ((nodesFinal[i]?).map (·.claim)).getD (.bvar 0)) := by
  induction rows generalizing idxStore nodes with
  | nil =>
      simp only [Layout.run, Option.some.injEq] at hrun
      subst hrun
      exact ⟨idxStore, nodes, rfl, by simp, by simp [totalPortReads], hvalid, hbound, rfl⟩
  | cons r rs ih =>
      simp only [Layout.run, Bind.bind, Option.bind, Store.fetch_map] at hrun
      cases hf : idxStore.fetch r.args with
      | none => simp [hf] at hrun
      | some pair =>
          rcases pair with ⟨ids, idxStore'⟩
          simp only [hf, Option.map_some] at hrun
          have ⟨hidsBound, hb'⟩ := store_fetch_bound hbound hf
          have hpremsEq : ids.mapM (fun i => (nodes[i]?).map (·.claim)) =
              some (ids.map fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) :=
            mapM_getClaim_eq_map hidsBound
          have hok : checkNode definition r.op
              (ids.map fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) r.claim = true := by
            split at hrun
            · rename_i hinst; exact hinst
            · cases hrun
          simp only [ruleWitness, hok, ↓reduceIte] at hrun
          let nd : GSLTDagNode := ⟨r.op, ids, r.claim⟩
          have hdagPrem : dagNodePremises nodes nd =
              ids.map (fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0)) :=
            filterMap_getClaim_eq_map hidsBound
          have hvalid1 : ValidGSLTDag definition (nodes ++ [nd]) :=
            validGSLTDag_snoc hvalid hidsBound (by rw [hdagPrem]; exact hok)
          have hbound1 := store_write_bound (t := r.out) hb'
          have hlen1 : (nodes ++ [nd]).length = nodes.length + 1 := by simp
          have hmapEq : (idxStore'.write r.out nodes.length).map
              (fun i => (((nodes ++ [nd])[i]?).map (·.claim)).getD (.bvar 0)) =
              (idxStore'.map (fun i => ((nodes[i]?).map (·.claim)).getD (.bvar 0))).write r.out r.claim := by
            rw [← Store.write_map]
            have hlast : (((nodes ++ [nd])[nodes.length]?).map (·.claim)).getD (.bvar 0) = r.claim := by
              rw [List.getElem?_append_right (Nat.le_refl _)]; simp [nd]
            rw [hlast, store_map_claim_ext idxStore' nodes nd hb']
          rw [← hmapEq] at hrun
          obtain ⟨idxF, nodesF, hdag, hlen, hfan, hvF, hbF, hmF⟩ :=
            ih (idxStore'.write r.out nodes.length) (nodes ++ [nd]) hvalid1
              (by simpa [hlen1] using hbound1) hrun
          have hidsLen : ids.length = r.args.length := by
            have hfl : ∀ {α : Type} (m : Store S α) (ps : List (Port S)) (xs : List α) (u : Store S α),
                m.fetch ps = some (xs, u) → xs.length = ps.length := by
              intro α m ps
              induction ps generalizing m with
              | nil => intro xs u h; simp [Store.fetch] at h; rw [h.1]; rfl
              | cons p ps ihp =>
                  intro xs u h
                  simp only [Store.fetch, Bind.bind, Option.bind, Pure.pure] at h
                  cases hr : m.read p with
                  | none => simp [hr] at h
                  | some pair =>
                      rcases pair with ⟨x, m1⟩; simp only [hr] at h
                      cases hf2 : m1.fetch ps with
                      | none => simp [hf2] at h
                      | some pair2 =>
                          rcases pair2 with ⟨xs', u'⟩; simp only [hf2, Option.some.injEq, Prod.mk.injEq] at h
                          rw [← h.1]; exact congrArg Nat.succ (ihp m1 xs' u' hf2)
            exact hfl idxStore r.args ids idxStore' hf
          refine ⟨idxF, nodesF, ?_, ?_, ?_, hvF, hbF, hmF⟩
          · simp only [rowsToDagAux, Bind.bind, Option.bind, hf, hpremsEq, hok, ↓reduceIte]
            exact hdag
          · simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          · simp only [totalNodeFanIn, totalPortReads, List.map_append, List.sum_append,
              List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, nd] at hfan ⊢
            omega

/-! ### Memoized linear-size heap-sharing MMB stream emission from topological `GSLTDagNode` -/

mutual

/-- Emit a heap-shared `.mmb` proof stream for DAG node `nid`.
Already-visited nodes emit a single `.ref slot`; unvisited nodes emit children, build the
conclusion once via `emitMMBPreterm`, emit `.thmSave nid`, and record the allocated heap slot. -/
def emitMMBDagNode (nodes : List GSLTDagNode) (nid : Nat) (memo : List (Option Nat)) (nextHeap : Nat) :
    List ProofCmd × List (Option Nat) × Nat :=
  match (memo[nid]?).join with
  | some slot => ([.ref slot], memo, nextHeap)
  | none =>
      match nodes[nid]? with
      | none => ([], memo, nextHeap)
      | some nd =>
          let (childCmds, memo1, heap1) := emitMMBDagChildren nodes nid nd.premises memo nextHeap
          let claimCmds := emitMMBPreterm (encodePattern nd.claim)
          (childCmds ++ claimCmds ++ [.thmSave nid], memo1.set nid (some heap1), heap1 + 1)
termination_by (nid + 1, 0)

def emitMMBDagChildren (nodes : List GSLTDagNode) (bound : Nat) :
    List Nat → List (Option Nat) → Nat → List ProofCmd × List (Option Nat) × Nat
  | [], memo, nextHeap => ([], memo, nextHeap)
  | p :: ps, memo, nextHeap =>
      if _hlt : p < bound then
        let (c1, memo1, heap1) := emitMMBDagNode nodes p memo nextHeap
        let (c2, memo2, heap2) := emitMMBDagChildren nodes bound ps memo1 heap1
        (c1 ++ c2, memo2, heap2)
      else ([], memo, nextHeap)
termination_by ps _ _ => (bound, ps.length + 1)
decreasing_by
  · by_cases heq : p + 1 = bound
    · rw [heq]; exact Prod.Lex.right _ (by omega)
    · exact Prod.Lex.left _ _ (by omega)
  · exact Prod.Lex.right _ (by simp)

end

/-- Top-level heap-shared `.mmb` stream compiled from a topological DAG at `rootId`. -/
def compileDagNodeToMMB (nodes : List GSLTDagNode) (rootId : Nat) : List ProofCmd :=
  (emitMMBDagNode nodes rootId (List.replicate nodes.length none) 0).1

/-- Count of proof-inference / heap-reference commands (`.thmSave` and `.ref`) in a stream. -/
def proofStepCount (cmds : List ProofCmd) : Nat :=
  (cmds.map fun c => match c with | .thmSave _ | .ref _ => 1 | _ => 0).sum

theorem proofStepCount_append (c₁ c₂ : List ProofCmd) :
    proofStepCount (c₁ ++ c₂) = proofStepCount c₁ + proofStepCount c₂ := by
  simp [proofStepCount]

mutual

theorem proofStepCount_emitMMBPreterm :
    ∀ {s : Nat} {e : Preterm}, GSLTPreterm s e → proofStepCount (emitMMBPreterm e) = 0
  | _, _, .app (t := t) (args := args) _ hargs => by
      rw [emitMMBPreterm_applyArgs, proofStepCount_append, proofStepCount_emitMMBPreterms hargs]
      rfl

theorem proofStepCount_emitMMBPreterms :
    ∀ {ss : List Nat} {es : List Preterm}, GSLTPreterms ss es →
      proofStepCount (es.flatMap emitMMBPreterm) = 0
  | _, _, .nil => rfl
  | _, _, .cons hhd htl => by
      rw [List.flatMap_cons, proofStepCount_append, proofStepCount_emitMMBPreterm hhd,
        proofStepCount_emitMMBPreterms htl]

end

/-- Potential function over `memo` for linear shared-DAG size bounds. -/
def dagPotentialFrom (weight : Nat → Nat) : Nat → List (Option Nat) → Nat
  | _, [] => 0
  | k, none :: rest => weight k + dagPotentialFrom weight (k + 1) rest
  | k, some _ :: rest => dagPotentialFrom weight (k + 1) rest

def dagPotential (weight : Nat → Nat) (memo : List (Option Nat)) : Nat :=
  dagPotentialFrom weight 0 memo

def nodeProofWeight (nodes : List GSLTDagNode) (i : Nat) : Nat :=
  match nodes[i]? with
  | none => 0
  | some nd => 1 + nd.premises.length

def nodeFullWeight (nodes : List GSLTDagNode) (i : Nat) : Nat :=
  match nodes[i]? with
  | none => 0
  | some nd => 1 + (emitMMBPreterm (encodePattern nd.claim)).length + nd.premises.length

private theorem dagPotentialFrom_set_some (weight : Nat → Nat) :
    ∀ (k id slot : Nat) (memo : List (Option Nat)),
      memo[id]? = some none →
      dagPotentialFrom weight k (memo.set id (some slot)) + weight (k + id) =
        dagPotentialFrom weight k memo
  | _, _, _, [], h => by cases h
  | k, 0, slot, none :: rest, _ => by
      simp only [List.set_cons_zero, dagPotentialFrom, Nat.add_zero]
      omega
  | _, 0, _, some _ :: _, h => by cases h
  | k, id + 1, slot, opt :: rest, h => by
      have ih := dagPotentialFrom_set_some weight (k + 1) id slot rest (by simpa using h)
      have hidx : k + 1 + id = k + (id + 1) := by omega
      rw [hidx] at ih
      cases opt <;> simp only [List.set_cons_succ, dagPotentialFrom] <;> omega

private theorem dagPotential_set_some (weight : Nat → Nat) {id slot : Nat}
    {memo : List (Option Nat)} (h : memo[id]? = some none) :
    dagPotential weight (memo.set id (some slot)) + weight id = dagPotential weight memo := by
  simpa [dagPotential] using dagPotentialFrom_set_some weight 0 id slot memo h

private theorem dagPotentialFrom_replicate_none (weight : Nat → Nat) (k n : Nat) :
    dagPotentialFrom weight k (List.replicate n none) =
      ((List.range n).map fun i => weight (k + i)).sum := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, dagPotentialFrom, ih (k + 1)]
      rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, Nat.add_zero]
      congr 1
      rw [List.map_map]
      apply congrArg List.sum
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_def]
      congr 1; omega

private theorem sum_range_getElem_map {α : Type} (xs : List α) (f : α → Nat) :
    ((List.range xs.length).map fun i => (xs[i]?.map f).getD 0).sum = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
        List.map_cons, List.sum_cons]
      simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some, List.map_map]
      congr 1

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_map_one {α : Type} (xs : List α) :
    (xs.map fun _ => 1).sum = xs.length := by
  induction xs with
  | nil => rfl
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem dagPotential_replicate_proof (nodes : List GSLTDagNode) :
    dagPotential (nodeProofWeight nodes) (List.replicate nodes.length none) =
      nodes.length + totalNodeFanIn nodes := by
  unfold dagPotential
  rw [dagPotentialFrom_replicate_none]
  have hfn : ∀ i, nodeProofWeight nodes (0 + i) =
      ((nodes[i]?).map fun nd => 1 + nd.premises.length).getD 0 := by
    intro i; simp only [Nat.zero_add, nodeProofWeight]; cases nodes[i]? <;> rfl
  simp_rw [hfn]
  rw [sum_range_getElem_map, sum_map_add, sum_map_one]
  rfl

theorem dagPotential_replicate_full (nodes : List GSLTDagNode) :
    dagPotential (nodeFullWeight nodes) (List.replicate nodes.length none) =
      nodes.length + totalClaimEmitSize nodes + totalNodeFanIn nodes := by
  unfold dagPotential
  rw [dagPotentialFrom_replicate_none]
  have hfn : ∀ i, nodeFullWeight nodes (0 + i) =
      ((nodes[i]?).map fun nd =>
        (1 + (emitMMBPreterm (encodePattern nd.claim)).length) + nd.premises.length).getD 0 := by
    intro i; simp only [Nat.zero_add, nodeFullWeight]; cases nodes[i]? <;> rfl
  simp_rw [hfn]
  rw [sum_range_getElem_map, sum_map_add, sum_map_add, sum_map_one]
  rfl

/-- Heap invariant linking memoized DAG slots to verified MMB `.proof` heap cells. -/
def HeapSoundDag (nodes : List GSLTDagNode) (memo : List (Option Nat))
    (st : Formats.MMB.State) : Prop :=
  memo.length = nodes.length ∧
  ∀ (i slot : Nat) (nd : GSLTDagNode),
    nodes[i]? = some nd → memo[i]? = some (some slot) →
    ∃ eIdx, st.heap[slot]? = some (.proof eIdx) ∧
      StoreRep st.store eIdx (encodePattern nd.claim) patSort

private theorem heapSoundDag_mono {nodes : List GSLTDagNode} {memo : List (Option Nat)}
    {st : Formats.MMB.State} (hs : HeapSoundDag nodes memo st)
    (ext : List Alloc) (hExt : List Elem) (stk : List Elem) :
    HeapSoundDag nodes memo
      { st with store := st.store ++ ext, heap := st.heap ++ hExt, stack := stk } := by
  refine ⟨hs.1, fun i slot nd hnd hmemo => ?_⟩
  obtain ⟨eIdx, hheap, hrep⟩ := hs.2 i slot nd hnd hmemo
  exact ⟨eIdx, getElem?_append_of_some hheap, StoreRep.mono ext hrep⟩

private theorem lex_of_lt_bound {p bound k : Nat} (h : p < bound) :
    Prod.Lex (· < ·) (· < ·) (p + 1, 0) (bound, k + 1) := by
  by_cases heq : p + 1 = bound
  · rw [heq]; exact Prod.Lex.right _ (Nat.zero_lt_succ _)
  · exact Prod.Lex.left _ _ (by omega)

mutual

/-- Joint execution and linear-size invariant for memoized heap-shared MMB DAG emission. -/
theorem emitMMBDagNode_spec {definition : ValidatedCalculusLanguageDef}
    {nodes : List GSLTDagNode} (hvalid : ValidGSLTDag definition nodes)
    (nid : Nat) (nd : GSLTDagNode) (hnd : nodes[nid]? = some nd)
    (memo : List (Option Nat)) (st : Formats.MMB.State)
    (hs : HeapSoundDag nodes memo st) :
    let res := emitMMBDagNode nodes nid memo st.heap.length
    ∃ ext hExt eIdx,
      Formats.MMB.run (gsltDagTables nodes) .assertion st res.1 =
        some { st with store := st.store ++ ext, stack := .proof eIdx :: st.stack,
                       heap := st.heap ++ hExt } ∧
      res.2.2 = (st.heap ++ hExt).length ∧
      StoreRep (st.store ++ ext) eIdx (encodePattern nd.claim) patSort ∧
      HeapSoundDag nodes res.2.1
        { st with store := st.store ++ ext, stack := .proof eIdx :: st.stack,
                  heap := st.heap ++ hExt } ∧
      (∀ k, nid < k → res.2.1[k]? = memo[k]?) ∧
      proofStepCount res.1 + dagPotential (nodeProofWeight nodes) res.2.1 ≤
        (if memo[nid]? = some none then 0 else 1) + dagPotential (nodeProofWeight nodes) memo ∧
      res.1.length + dagPotential (nodeFullWeight nodes) res.2.1 ≤
        (if memo[nid]? = some none then 0 else 1) + dagPotential (nodeFullWeight nodes) memo := by
  dsimp only
  have hidLt : nid < nodes.length := (List.getElem?_eq_some_iff.mp hnd).1
  have hidMemo : nid < memo.length := by rw [hs.1]; exact hidLt
  rw [emitMMBDagNode.eq_def]
  cases hmemo : memo[nid]? with
  | none => exact False.elim (by rw [List.getElem?_eq_getElem hidMemo] at hmemo; cases hmemo)
  | some opt =>
      cases opt with
      | some slot =>
          simp only [Option.join_some]
          obtain ⟨eIdx, hheap, hrep⟩ := hs.2 nid slot nd hnd hmemo
          have hstep : Formats.MMB.step (gsltDagTables nodes) .assertion st (.ref slot) =
              some { st with stack := .proof eIdx :: st.stack } := by
            simp [Formats.MMB.step, hheap, State.push]
          refine ⟨[], [], eIdx, ?_, by simp, by simpa using hrep,
            by simpa using heapSoundDag_mono hs [] [] (.proof eIdx :: st.stack),
            fun _ _ => trivial, ?_, ?_⟩
          · simp [Formats.MMB.run, hstep]
          · simp [proofStepCount]
          · simp
      | none =>
          simp only [Option.join_some, hnd]
          have hpremsLt : ∀ p ∈ nd.premises, p < nid := (hvalid nid nd hnd).1
          have hch := emitMMBDagChildren_spec hvalid nid nd.premises hpremsLt memo st hs
          rcases hchEq : emitMMBDagChildren nodes nid nd.premises memo st.heap.length with ⟨childCmds, memo1, heap1⟩
          rw [hchEq] at hch
          rcases hch with ⟨ext1, hExt1, premIds, hrun1, hheap1, hreps1, hs1, hkeep1, hstep1, hlen1⟩
          dsimp only at hrun1 hheap1 hreps1 hs1 hkeep1 hstep1 hlen1
          let st1 : Formats.MMB.State :=
            { st with store := st.store ++ ext1,
                      stack := (premIds.map Elem.proof).reverse ++ st.stack,
                      heap := st.heap ++ hExt1 }
          have hclaimRun := emitMMBPreterm_run (gsltDagTables nodes) rfl
            (encodePattern_gsltPreterm nd.claim) st1
          obtain ⟨ext2, eIdx, hrun2, hrepClaim⟩ := hclaimRun
          let st2 : Formats.MMB.State :=
            { st1 with store := st1.store ++ ext2, stack := .expr eIdx :: st1.stack }
          have hthmEntry : (gsltDagTables nodes).thms[nid]? =
              some (dagThmEntry (dagNodePremises nodes nd) nd.claim) := by
            simp [gsltDagTables, hnd]
          have hreps2 : List.Forall₂ (fun i e => StoreRep st2.store i e patSort)
              premIds ((dagNodePremises nodes nd).map encodePattern) := by
            have hfm : ∀ (ps : List Nat),
                (ps.filterMap fun p => (nodes[p]?).map (·.claim)).map encodePattern =
                  ps.filterMap fun p => (nodes[p]?).map (fun x => encodePattern x.claim) := by
              intro ps
              induction ps with
              | nil => rfl
              | cons p ps ihp =>
                  simp only [List.filterMap_cons]
                  cases nodes[p]? <;> simp [ihp]
            have hmono := List.Forall₂.imp (fun {i e} hr => StoreRep.mono ext2 hr) hreps1
            simpa [dagNodePremises, hfm nd.premises, st2, st1] using hmono
          have hunify : unifyRun st2.store .apply
              ⟨[eIdx], [], st1.stack, st1.hyps⟩
              (dagThmEntry (dagNodePremises nodes nd) nd.claim).unify =
              some ⟨[], [], st.stack, st.hyps⟩ := by
            unfold dagThmEntry
            rw [unifyRun_of_storeRep .apply hrepClaim [] [] st1.stack st1.hyps _]
            have hhyps := unifyRun_of_unifyOfHyps hreps2 [] st.stack st.hyps []
            simpa [st2, st1, List.append_assoc, unifyRun] using hhyps
          have hthmStep : Formats.MMB.step (gsltDagTables nodes) .assertion st2 (.thmSave nid) =
              some { st with store := st.store ++ (ext1 ++ ext2),
                             stack := .proof eIdx :: st.stack,
                             heap := st.heap ++ (hExt1 ++ [.proof eIdx]) } := by
            unfold Formats.MMB.step stepThm
            dsimp only [↓reduceIte, Bind.bind, Option.bind, Pure.pure]
            rw [hthmEntry]
            dsimp only [st2, State.popExpr, State.pop, State.popExprs, dagThmEntry,
              List.length_nil, List.mapM_nil, List.zip_nil_left, List.all_nil,
              thmArgsDisjoint, thmArgsDisjoint.go, List.map_nil, Bool.and_self, ↓reduceIte]
            change (unifyRun st2.store .apply ⟨[eIdx], [], st1.stack, st1.hyps⟩
              (dagThmEntry (dagNodePremises nodes nd) nd.claim).unify).bind _ = _
            rw [hunify]
            simp [st1, List.append_assoc]
          have hmemo1None : memo1[nid]? = some none := by
            rw [hkeep1 nid (Nat.le_refl _), hmemo]
          have hrepClaim' : StoreRep (st.store ++ (ext1 ++ ext2)) eIdx (encodePattern nd.claim) patSort := by
            simpa [st2, st1, List.append_assoc] using hrepClaim
          have hs2 : HeapSoundDag nodes (memo1.set nid (some heap1))
              { st with store := st.store ++ (ext1 ++ ext2),
                        stack := .proof eIdx :: st.stack,
                        heap := st.heap ++ (hExt1 ++ [.proof eIdx]) } := by
            refine ⟨by simp [hs1.1], fun j slot' nd' hnd' hjMemo => ?_⟩
            by_cases hjeq : j = nid
            · subst hjeq
              have hlt1 : j < memo1.length := by rw [hs1.1]; exact hidLt
              rw [List.getElem?_set_self hlt1] at hjMemo
              obtain rfl := Option.some.inj (Option.some.inj hjMemo)
              obtain rfl := Option.some.inj (hnd.symm.trans hnd')
              refine ⟨eIdx, ?_, hrepClaim'⟩
              rw [← List.append_assoc, hheap1]
              simp
            · rw [List.getElem?_set_ne (Ne.symm hjeq)] at hjMemo
              obtain ⟨eIdx', hheap', hrep'⟩ := hs1.2 j slot' nd' hnd' hjMemo
              dsimp only at hheap'
              refine ⟨eIdx', ?_, ?_⟩
              · dsimp only
                rw [← List.append_assoc]
                exact getElem?_append_of_some hheap'
              · dsimp only
                rw [← List.append_assoc]
                exact StoreRep.mono ext2 hrep'
          have hpotProof := dagPotential_set_some (nodeProofWeight nodes) (slot := heap1) hmemo1None
          have hpotFull := dagPotential_set_some (nodeFullWeight nodes) (slot := heap1) hmemo1None
          have hwp : nodeProofWeight nodes nid = 1 + nd.premises.length := by
            simp [nodeProofWeight, hnd]
          have hwf : nodeFullWeight nodes nid =
              1 + (emitMMBPreterm (encodePattern nd.claim)).length + nd.premises.length := by
            simp [nodeFullWeight, hnd]
          rw [hwp] at hpotProof
          rw [hwf] at hpotFull
          have hclaimSteps : proofStepCount (emitMMBPreterm (encodePattern nd.claim)) = 0 :=
            proofStepCount_emitMMBPreterm (encodePattern_gsltPreterm nd.claim)
          have hthmSteps : proofStepCount [.thmSave nid] = 1 := rfl
          refine ⟨ext1 ++ ext2, hExt1 ++ [.proof eIdx], eIdx, ?_, ?_, hrepClaim', hs2, ?_, ?_, ?_⟩
          · rw [mmb_run_append, mmb_run_append, hrun1, Option.bind_some, hrun2, Option.bind_some]
            change (Formats.MMB.step (gsltDagTables nodes) .assertion st2 (.thmSave nid)).bind
              (fun s => Formats.MMB.run (gsltDagTables nodes) .assertion s []) = _
            rw [hthmStep]
            rfl
          · simp [hheap1, List.length_append]
          · intro k hk
            rw [List.getElem?_set_ne (by omega)]
            exact hkeep1 k (by omega)
          · simp only [↓reduceIte, proofStepCount_append, hclaimSteps, hthmSteps]
            omega
          · simp only [↓reduceIte, List.length_append, List.length_singleton]
            omega
termination_by (nid + 1, 0)

theorem emitMMBDagChildren_spec {definition : ValidatedCalculusLanguageDef}
    {nodes : List GSLTDagNode} (hvalid : ValidGSLTDag definition nodes)
    (bound : Nat) : (ps : List Nat) → (hbound : ∀ p ∈ ps, p < bound) →
    (memo : List (Option Nat)) → (st : Formats.MMB.State) →
    (hs : HeapSoundDag nodes memo st) →
    let res := emitMMBDagChildren nodes bound ps memo st.heap.length
    ∃ ext hExt premIds,
      Formats.MMB.run (gsltDagTables nodes) .assertion st res.1 =
        some { st with store := st.store ++ ext,
                       stack := (premIds.map Elem.proof).reverse ++ st.stack,
                       heap := st.heap ++ hExt } ∧
      res.2.2 = (st.heap ++ hExt).length ∧
      List.Forall₂ (fun i e => StoreRep (st.store ++ ext) i e patSort)
        premIds (ps.filterMap fun p => (nodes[p]?).map (fun nd => encodePattern nd.claim)) ∧
      HeapSoundDag nodes res.2.1
        { st with store := st.store ++ ext,
                  stack := (premIds.map Elem.proof).reverse ++ st.stack,
                  heap := st.heap ++ hExt } ∧
      (∀ k, bound ≤ k → res.2.1[k]? = memo[k]?) ∧
      proofStepCount res.1 + dagPotential (nodeProofWeight nodes) res.2.1 ≤
        ps.length + dagPotential (nodeProofWeight nodes) memo ∧
      res.1.length + dagPotential (nodeFullWeight nodes) res.2.1 ≤
        ps.length + dagPotential (nodeFullWeight nodes) memo
  | [], _, memo, st, hs => by
      dsimp only
      rw [emitMMBDagChildren.eq_def]
      refine ⟨[], [], [], by simp [Formats.MMB.run], by simp, .nil, by simpa using hs,
        fun _ _ => rfl, by simp [proofStepCount], by simp⟩
  | p :: ps', hbound, memo, st, hs => by
      dsimp only
      rw [emitMMBDagChildren.eq_def]
      have hpLt : p < bound := hbound p List.mem_cons_self
      simp only [hpLt, ↓reduceDIte]
      have hps'Lt : ∀ q ∈ ps', q < bound := fun q mq => hbound q (List.mem_cons_of_mem _ mq)
      cases hndp : nodes[p]? with
      | none =>
          have hnone1 : emitMMBDagNode nodes p memo st.heap.length = ([], memo, st.heap.length) := by
            rw [emitMMBDagNode.eq_def]
            have hpGe : nodes.length ≤ p := List.getElem?_eq_none_iff.mp hndp
            have hmp : memo[p]? = none := List.getElem?_eq_none_iff.mpr (by rw [hs.1]; exact hpGe)
            simp [hmp, hndp]
          have hch := emitMMBDagChildren_spec hvalid bound ps' hps'Lt memo st hs
          rcases hch with ⟨ext2, hExt2, premIds2, hrun2, hheap2, hreps2, hs2, hkeep2, hstep2, hlen2⟩
          simp only [hnone1, List.nil_append, List.filterMap_cons, hndp, Option.map_none,
            List.length_cons]
          exact ⟨ext2, hExt2, premIds2, hrun2, hheap2, hreps2, hs2, hkeep2,
            Nat.le_trans hstep2 (by omega), Nat.le_trans hlen2 (by omega)⟩
      | some ndp =>
          have h1 := emitMMBDagNode_spec hvalid p ndp hndp memo st hs
          rcases h1Eq : emitMMBDagNode nodes p memo st.heap.length with ⟨c1, memo1, heap1⟩
          rw [h1Eq] at h1
          rcases h1 with ⟨ext1, hExt1, eIdx1, hrun1, hheap1, hrep1, hs1, hkeep1, hstep1, hlen1⟩
          dsimp only at hrun1 hheap1 hrep1 hs1 hkeep1 hstep1 hlen1
          let st1 : Formats.MMB.State :=
            { st with store := st.store ++ ext1, stack := .proof eIdx1 :: st.stack,
                      heap := st.heap ++ hExt1 }
          have hst1Heap : st1.heap.length = heap1 := hheap1.symm
          have h2 := emitMMBDagChildren_spec hvalid bound ps' hps'Lt memo1 st1 hs1
          rw [hst1Heap] at h2
          rcases h2Eq : emitMMBDagChildren nodes bound ps' memo1 heap1 with ⟨c2, memo2, heap2⟩
          rw [h2Eq] at h2
          rcases h2 with ⟨ext2, hExt2, premIds2, hrun2, hheap2, hreps2, hs2, hkeep2, hstep2, hlen2⟩
          dsimp only at hrun2 hheap2 hreps2 hs2 hkeep2 hstep2 hlen2
          have h1bound : (if memo[p]? = some none then 0 else 1) ≤ 1 := by split <;> omega
          refine ⟨ext1 ++ ext2, hExt1 ++ hExt2, eIdx1 :: premIds2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [mmb_run_append, hrun1, Option.bind_some]
            simpa [st1, List.append_assoc] using hrun2
          · simpa [st1, List.append_assoc] using hheap2
          · simp only [List.filterMap_cons, hndp, Option.map_some]
            rw [← List.append_assoc]
            exact .cons (StoreRep.mono ext2 hrep1) (by simpa [st1, List.append_assoc] using hreps2)
          · simpa [st1, List.append_assoc] using hs2
          · intro k hk
            exact (hkeep2 k hk).trans (hkeep1 k (by omega))
          · rw [proofStepCount_append]
            simp only [List.length_cons]
            omega
          · rw [List.length_append]
            simp only [List.length_cons]
            omega
termination_by ps _ _ _ _ => (bound, ps.length + 1)
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Prod.Lex.right _ (by simp)
    | exact lex_of_lt_bound (by assumption)

end

/-- **Main Pillar 3A Theorem (General Shared Q-DAG → Linear-Size Heap-Shared MMB Stream):**
Every accepted shared GSLT Q-DAG (`Layout.run` with arbitrary `TAKE`/`KEEP`/`BORROW`/`SAVE`
slot reuse) compiles directly into a verified MMB proof stream accepted by BOTH
`Systems.MM0.streamChecker` AND `Systems.MM0Proofs.running`, proving `claim` via
`Systems.MM0.streamChecker_sound`, with exact linear shared-DAG size (`O(m + P)` proof steps
and each distinct node's conclusion emitted at most once — zero exponential blow-up). -/
theorem compileDag_stream_accepted_and_linear {S : Type} [DecidableEq S]
    (definition : ValidatedCalculusLanguageDef) (rows : List (ProofRow S))
    {m u : Store S Pattern} {rootPort : Port S} {claim : Pattern}
    (hrun : Layout.run (ruleWitness definition) Store.empty rows = some m)
    (hread : m.read rootPort = some (claim, u)) :
    ∃ (nodes : List GSLTDagNode) (rootId : Nat) (stream : List ProofCmd),
      ValidGSLTDag definition nodes ∧
      nodes.length = rows.length ∧
      totalNodeFanIn nodes = totalPortReads rows ∧
      stream = compileDagNodeToMMB nodes rootId ∧
      (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry claim) stream = true ∧
      (Systems.MM0Proofs.running (gsltDagTables nodes) (fun _ => true)).check
        (dagRootEntry claim) stream = true ∧
      Systems.MM0.StreamClaim gsltTermSignature (fun _ => none) (dagTheoremSignature nodes)
        (gsltDagTables nodes) (dagRootEntry claim) ∧
      proofStepCount stream ≤ rows.length + totalPortReads rows ∧
      stream.length ≤ rows.length + totalPortReads rows + totalClaimEmitSize nodes := by
  have hrun0 : Layout.run (ruleWitness definition)
      ((Store.empty : Store S Nat).map fun i => (([][i]? : Option GSLTDagNode).map (·.claim)).getD (.bvar 0))
      rows = some m := by
    simpa [Store.map, Store.empty, Bank.map] using hrun
  have hvalid0 : ValidGSLTDag definition [] := fun _ _ h => by cases h
  have hbound0 : ∀ i, (∃ s, i ∈ (Store.empty : Store S Nat).stack s) ∨
      (∃ s k, Bank.lookup ((Store.empty : Store S Nat).bank s) k = some i) → i < ([] : List GSLTDagNode).length := by
    intro i hi
    rcases hi with ⟨_, h⟩ | ⟨_, _, h⟩ <;> simp [Store.empty, Bank.lookup] at h
  obtain ⟨idxF, nodes, _, hlen, hfan, hvF, hbF, hmF⟩ :=
    rowsToDagAux_of_layoutRun definition rows Store.empty [] hvalid0 hbound0 hrun0
  rw [hmF, Store.read_map] at hread
  obtain ⟨⟨rootId, uIdx⟩, hreadIdx, hpair⟩ := Option.map_eq_some_iff.mp hread
  have hclaimEq : ((nodes[rootId]?).map (·.claim)).getD (.bvar 0) = claim := (Prod.mk.inj hpair).1
  have hrootLt : rootId < nodes.length := (store_read_bound hbF hreadIdx).1
  obtain ⟨ndRoot, hndRoot⟩ : ∃ nd, nodes[rootId]? = some nd :=
    ⟨nodes[rootId]'hrootLt, List.getElem?_eq_getElem hrootLt⟩
  have hndClaim : ndRoot.claim = claim := by
    rw [hndRoot] at hclaimEq; simpa using hclaimEq
  let memo0 : List (Option Nat) := List.replicate nodes.length none
  let st0 : Formats.MMB.State := ⟨[], [], [], [], 0, 0⟩
  have hs0 : HeapSoundDag nodes memo0 st0 := by
    refine ⟨by simp [memo0], fun i slot _ _ hm => ?_⟩
    by_cases hi : i < nodes.length
    · simp [memo0, hi] at hm
    · rw [List.getElem?_eq_none (by simp [memo0]; omega)] at hm; cases hm
  have hspec := emitMMBDagNode_spec hvF rootId ndRoot hndRoot memo0 st0 hs0
  rcases hspec with ⟨ext, hExt, eIdx, hmmbRun, _, hrepRoot, _, _, hstepBound, hlenBound⟩
  have hmemo0Root : memo0[rootId]? = some none := by
    simp [memo0, hrootLt]
  have hload : loadArgs (gsltDagTables nodes).sorts (dagRootEntry claim).args = some st0 := rfl
  have htype : (st0.store ++ ext)[eIdx]?.map (·.type) = some ⟨patSort, false, ∅⟩ :=
    hrepRoot.typeOf
  have hunifyRoot : unifyRun (st0.store ++ ext) .statement
      ⟨[eIdx], [], [], []⟩ (dagRootEntry claim).unify = some ⟨[], [], [], []⟩ := by
    unfold dagRootEntry
    rw [← hndClaim, unifyRun_of_storeRep .statement hrepRoot [] [] [] [] []]
    rfl
  have hfin : finishAssertion (gsltDagTables nodes) (dagRootEntry claim)
      { st0 with store := st0.store ++ ext, stack := [.proof eIdx], heap := st0.heap ++ hExt } false = true := by
    simp only [finishAssertion, State.typeOf, htype, Option.bind_some, gsltDagTables, gsltMMBSorts,
      patSort, List.getElem?_cons_zero, Option.map_some, Option.getD_some, Bool.true_and]
    have hargs0 : List.map (fun x => (x, false)) (List.range (dagRootEntry claim).args.length) = [] := rfl
    rw [hargs0, hunifyRoot]
    rfl
  have hchk : (Systems.MM0.streamChecker (gsltDagTables nodes)).check
      (dagRootEntry claim) (compileDagNodeToMMB nodes rootId) = true := by
    unfold Systems.MM0.streamChecker compileDagNodeToMMB
    change checkAssertion (gsltDagTables nodes) (dagRootEntry claim)
      (emitMMBDagNode nodes rootId memo0 st0.heap.length).1 false = true
    rw [checkAssertion_of_run _ _ _ _ st0 _ hload hmmbRun]
    exact hfin
  have hrunning : (Systems.MM0Proofs.running (gsltDagTables nodes) (fun _ => true)).check
      (dagRootEntry claim) (compileDagNodeToMMB nodes rootId) = true := by
    rw [Systems.MM0Proofs.running_check]
    exact hchk
  have hstreamClaim := Systems.MM0.streamChecker_sound (gsltDagTables_kernelDeclarations nodes)
    (dagRootEntry claim) (compileDagNodeToMMB nodes rootId) hchk
  have hpotP : dagPotential (nodeProofWeight nodes) memo0 = nodes.length + totalNodeFanIn nodes :=
    dagPotential_replicate_proof nodes
  have hpotF : dagPotential (nodeFullWeight nodes) memo0 =
      nodes.length + totalClaimEmitSize nodes + totalNodeFanIn nodes :=
    dagPotential_replicate_full nodes
  simp only [hmemo0Root, ↓reduceIte, Nat.zero_add] at hstepBound hlenBound
  simp only [List.length_nil, Nat.zero_add] at hlen
  have hfan' : totalNodeFanIn nodes = totalPortReads rows := by
    simpa [totalNodeFanIn] using hfan
  rw [hpotP, hlen, hfan'] at hstepBound
  rw [hpotF, hlen, hfan'] at hlenBound
  refine ⟨nodes, rootId, compileDagNodeToMMB nodes rootId, hvF, hlen, hfan', rfl,
    hchk, hrunning, hstreamClaim, ?_, ?_⟩
  · change proofStepCount (emitMMBDagNode nodes rootId memo0 st0.heap.length).1 ≤ _
    omega
  · change (emitMMBDagNode nodes rootId memo0 st0.heap.length).1.length ≤ _
    omega

/-! ### Part 3B: Fixed 2-theorem schematic `expMMBTables` (`11 * k + 7` cmds) vs exponential `ProofWitness` trees (`≥ 2 ^ k`) -/

/-- Regular `ExprType` helper for schematic `expMMBTables`. -/
abbrev expPropType : ExprType := ⟨0, false, ∅⟩
abbrev expLevelType : ExprType := ⟨1, false, ∅⟩
abbrev expObjType : ExprType := ⟨2, false, ∅⟩

/-- Fixed 3-sort, 4-term, 2-theorem schematic MMB table for `GSLTProofs.expCorpus`
(completely independent of `k`!):
- Sort `0`: `prop` (provable), Sort `1`: `level`, Sort `2`: `obj`
- Terms: `0 = Zero`, `1 = Succ(l)`, `2 = A`, `3 = Chain(l, x, y)`
- Theorems:
  - `0 = base`: `(src dst : obj) ⊢ Chain Zero src dst`
  - `1 = compose`: `(prev : level) (src mid dst : obj), Chain prev src mid, Chain prev mid dst ⊢ Chain (Succ prev) src dst` -/
def expMMBTables : Tables where
  sorts := [{ provable := true }, {}, {}]
  terms :=
    [ ⟨1, [], expLevelType, none⟩
    , ⟨1, [expLevelType], expLevelType, none⟩
    , ⟨2, [], expObjType, none⟩
    , ⟨0, [expLevelType, expObjType, expObjType], expPropType, none⟩ ]
  thms :=
    [ ⟨[expObjType, expObjType], [.term 3, .term 0, .ref 0, .ref 1]⟩
    , ⟨[expLevelType, expObjType, expObjType, expObjType],
        [ .term 3, .term 1, .ref 0, .ref 1, .ref 3
        , .hyp, .term 3, .ref 0, .ref 2, .ref 3
        , .hyp, .term 3, .ref 0, .ref 1, .ref 2 ]⟩ ]

def expMMBLevelPreterm : Nat → Preterm
  | 0 => .term 0
  | n + 1 => .app (.term 1) (expMMBLevelPreterm n)

def expMMBClaimPreterm (n : Nat) : Preterm :=
  Preterm.applyArgs (.term 3) [expMMBLevelPreterm n, .term 2, .term 2]

def expMMBLevelUnify : Nat → List UnifyCmd → List UnifyCmd
  | 0, tail => .term 0 :: tail
  | n + 1, tail => .term 1 :: expMMBLevelUnify n tail

/-- Statement entry `⊢ Chain (Succ^k Zero) A A` in `expMMBTables`. -/
def expMMBEntry (k : Nat) : ThmEntry :=
  ⟨[], .term 3 :: expMMBLevelUnify k [.term 2, .term 2]⟩

/-- Base 7-command MMB prelude building `A` (heap[0]), `Zero` (heap[1]), and
`⊢ Chain Zero A A` (heap[2], left on stack). -/
def expMMBBase : List ProofCmd :=
  [.termSave 2, .ref 0, .termSave 0, .ref 0, .ref 0, .term 3, .thmSave 0]

/-- Single 11-command doubling step at level `n`: duplicates `.proof (2n+2)` via `.ref`,
allocates `Succ(l_n)` at heap[2n+3], and derives `⊢ Chain (Succ l_n) A A` at heap[2n+4]. -/
def expMMBStep (n : Nat) : List ProofCmd :=
  [ .ref (2 * n + 2)
  , .ref (2 * n + 1), .ref 0, .ref 0, .ref 0
  , .ref (2 * n + 1), .termSave 1, .ref 0, .ref 0, .term 3
  , .thmSave 1 ]

/-- Linear-size heap-shared MMB proof stream of `expClaim k` over fixed `expMMBTables`. -/
def expMMBStream : Nat → List ProofCmd
  | 0 => expMMBBase
  | k + 1 => expMMBStream k ++ expMMBStep k

theorem expMMBStream_length (k : Nat) : (expMMBStream k).length = 11 * k + 7 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [expMMBStream, List.length_append, ih, expMMBStep, List.length_cons, List.length_nil]
      omega

theorem expMMBStream_heapGrowth (k : Nat) :
    ((expMMBStream k).map ProofCmd.heapGrowth).sum = 2 * k + 3 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [expMMBStream, List.map_append, List.sum_append, ih, expMMBStep,
        List.map_cons, List.map_nil, ProofCmd.heapGrowth, List.sum_cons, List.sum_nil]
      omega

/-- Exact store invariants for `expMMBStream k`. -/
def ExpARep (store : List Alloc) (eA : Nat) : Prop :=
  store[eA]? = some ⟨.app 2 [], expObjType⟩

inductive ExpLevelRep (store : List Alloc) : Nat → Nat → Prop where
  | zero {eZ : Nat} : store[eZ]? = some ⟨.app 0 [], expLevelType⟩ → ExpLevelRep store 0 eZ
  | succ {n ePrev eCur : Nat} :
      ExpLevelRep store n ePrev →
      store[eCur]? = some ⟨.app 1 [ePrev], expLevelType⟩ →
      ExpLevelRep store (n + 1) eCur

def ExpChainRep (store : List Alloc) (n eA eL eC : Nat) : Prop :=
  ExpARep store eA ∧ ExpLevelRep store n eL ∧
  store[eC]? = some ⟨.app 3 [eL, eA, eA], expPropType⟩

private theorem expARep_mono {store ext : List Alloc} {eA : Nat}
    (h : ExpARep store eA) : ExpARep (store ++ ext) eA :=
  getElem?_append_of_some h

private theorem expLevelRep_mono {store ext : List Alloc} {n eL : Nat}
    (h : ExpLevelRep store n eL) : ExpLevelRep (store ++ ext) n eL := by
  induction h with
  | zero h0 => exact .zero (getElem?_append_of_some h0)
  | succ _ hs ih => exact .succ ih (getElem?_append_of_some hs)

private theorem expChainRep_mono {store ext : List Alloc} {n eA eL eC : Nat}
    (h : ExpChainRep store n eA eL eC) : ExpChainRep (store ++ ext) n eA eL eC :=
  ⟨expARep_mono h.1, expLevelRep_mono h.2.1, getElem?_append_of_some h.2.2⟩

private theorem unifyRun_expLevelRep {store : List Alloc} {n eL : Nat}
    (h : ExpLevelRep store n eL) (rest : List Nat) (heap : List (Nat × Bool))
    (main : List Elem) (hyps : List Nat) (tail : List UnifyCmd) :
    unifyRun store .statement ⟨eL :: rest, heap, main, hyps⟩ (expMMBLevelUnify n tail) =
      unifyRun store .statement ⟨rest, heap, main, hyps⟩ tail := by
  induction h generalizing rest tail with
  | zero h0 =>
      simp [expMMBLevelUnify, unifyRun, unifyStep, unifyTerm, h0]
  | succ _ hs ih =>
      simp only [expMMBLevelUnify, unifyRun, unifyStep, unifyTerm, hs, ↓reduceIte,
        Bind.bind, Option.bind, List.singleton_append]
      exact ih rest tail

/-- Exact execution of `expMMBStream k` on `expMMBTables`: reaches a unique final state with
`stack = [.proof eC]`, `heap.length = 2 * k + 3`, and `ExpChainRep st.store k eA eL eC`. -/
theorem expMMBStream_run (k : Nat) :
    ∃ st eA eL eC,
      Formats.MMB.run expMMBTables .assertion ⟨[], [], [], [], 0, 0⟩ (expMMBStream k) = some st ∧
      st.stack = [.proof eC] ∧
      st.hyps = [] ∧
      st.heap.length = 2 * k + 3 ∧
      st.heap[0]? = some (.expr eA) ∧
      st.heap[2 * k + 1]? = some (.expr eL) ∧
      st.heap[2 * k + 2]? = some (.proof eC) ∧
      ExpChainRep st.store k eA eL eC := by
  induction k with
  | zero =>
      refine ⟨⟨[⟨.app 2 [], expObjType⟩, ⟨.app 0 [], expLevelType⟩, ⟨.app 3 [1, 0, 0], expPropType⟩],
        [.proof 2], [.expr 0, .expr 1, .proof 2], [], 0, 0⟩, 0, 1, 2, ?_, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
      · decide +kernel
      · exact ⟨rfl, .zero rfl, rfl⟩
  | succ k ih =>
      obtain ⟨st, eA, eL, eC, hrun, hstk, hhyps, hlen, h0, hL, hC, hrep⟩ := ih
      rcases hrep with ⟨hA, hLv, hCh⟩
      rw [expMMBStream, mmb_run_append, hrun, Option.bind_some]
      let allocL1 : Alloc := ⟨.app 1 [eL], expLevelType⟩
      let eL1 : Nat := st.store.length
      let allocC1 : Alloc := ⟨.app 3 [eL1, eA, eA], expPropType⟩
      let eC1 : Nat := st.store.length + 1
      let store1 : List Alloc := st.store ++ [allocL1]
      let store2 : List Alloc := store1 ++ [allocC1]
      have hLtype : st.store[eL]?.map (·.type) = some expLevelType := by
        cases hLv with
        | zero h => simp [h]
        | succ _ h => simp [h]
      have hAtype : st.store[eA]?.map (·.type) = some expObjType := by
        rw [ExpARep] at hA; simp [hA]
      have hL1get : store1[eL1]? = some allocL1 := by simp [store1, eL1]
      have hAget1 : store1[eA]? = some ⟨.app 2 [], expObjType⟩ := getElem?_append_of_some hA
      have hL1get2 : store2[eL1]? = some allocL1 := getElem?_append_of_some hL1get
      have hC1get2 : store2[eC1]? = some allocC1 := by simp [store2, store1, eC1]
      have hAget2 : store2[eA]? = some ⟨.app 2 [], expObjType⟩ := getElem?_append_of_some hAget1
      have hLget2 : store2[eL]? = st.store[eL]? := by
        have hlt : eL < st.store.length := by
          cases hLv with
          | zero h => exact (List.getElem?_eq_some_iff.mp h).1
          | succ _ h => exact (List.getElem?_eq_some_iff.mp h).1
        rw [show store2 = st.store ++ [allocL1, allocC1] by simp [store2, store1]]
        exact List.getElem?_append_left hlt
      have hCget2 : store2[eC]? = some ⟨.app 3 [eL, eA, eA], expPropType⟩ :=
        getElem?_append_of_some (getElem?_append_of_some hCh)
      have hL2type : store2[eL]?.map (·.type) = some expLevelType := by
        rw [hLget2]; exact hLtype
      have hA2type : store2[eA]?.map (·.type) = some expObjType := by simp [hAget2]
      have hL1type : store1[eL1]?.map (·.type) = some expLevelType := by simp [hL1get, allocL1]
      have hA1type : store1[eA]?.map (·.type) = some expObjType := by simp [hAget1]
      have h0ext : (st.heap ++ [.expr eL1])[0]? = some (.expr eA) := getElem?_append_of_some h0
      let stA : Formats.MMB.State :=
        { st with stack := [.expr eL, .expr eA, .expr eA, .expr eA, .expr eL, .proof eC, .proof eC] }
      let stB : Formats.MMB.State :=
        { st with store := store1,
                  stack := [.expr eL1, .expr eA, .expr eA, .expr eA, .expr eL, .proof eC, .proof eC],
                  heap := st.heap ++ [.expr eL1] }
      let stC : Formats.MMB.State :=
        { st with store := store2,
                  stack := [.expr eC1, .expr eA, .expr eA, .expr eA, .expr eL, .proof eC, .proof eC],
                  heap := st.heap ++ [.expr eL1] }
      let stD : Formats.MMB.State :=
        { st with store := store2, stack := [.proof eC1], heap := st.heap ++ [.expr eL1, .proof eC1] }
      have hrunA : Formats.MMB.run expMMBTables .assertion st
          [.ref (2 * k + 2), .ref (2 * k + 1), .ref 0, .ref 0, .ref 0, .ref (2 * k + 1)] = some stA := by
        simp [Formats.MMB.run, Formats.MMB.step, hC, hL, h0, hstk, State.push, stA]
      have hrunB : Formats.MMB.step expMMBTables .assertion stA (.termSave 1) = some stB := by
        unfold Formats.MMB.step stepTerm
        simp only [expMMBTables, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Bind.bind, Option.bind, Pure.pure, stA, State.popExprs, State.popExpr, State.pop,
          State.typeOf, List.length_cons, List.length_nil, List.nil_append,
          List.mapM_cons, List.mapM_nil, hLtype,
          List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil, ExprType.fits,
          expLevelType, beq_self_eq_true, Bool.not_false, Bool.true_or, Bool.and_self, ↓reduceIte,
          appDeps, List.foldr_cons, List.foldr_nil, Finset.empty_union, State.alloc, State.push,
          stB, store1, allocL1, eL1]
      have hrunC : Formats.MMB.run expMMBTables .assertion stB [.ref 0, .ref 0, .term 3] = some stC := by
        have hstepC : Formats.MMB.step expMMBTables .assertion
            { stB with stack := .expr eA :: .expr eA :: stB.stack } (.term 3) = some stC := by
          unfold Formats.MMB.step stepTerm
          have hst1Len : store1.length = eC1 := by simp [store1, eC1]
          simp only [expMMBTables, List.getElem?_cons_zero, List.getElem?_cons_succ,
            Bind.bind, Option.bind, Pure.pure, stB, State.popExprs, State.popExpr, State.pop,
            State.typeOf, List.length_cons, List.length_nil, List.nil_append, List.cons_append,
            List.mapM_cons, List.mapM_nil,
            hL1type, hA1type, List.zip_cons_cons, List.zip_nil_left, List.all_cons, List.all_nil,
            ExprType.fits, expLevelType, expObjType, expPropType, beq_self_eq_true, Bool.not_false,
            Bool.true_or, Bool.and_self, Bool.false_eq_true, ↓reduceIte, appDeps, List.foldr_cons,
            List.foldr_nil, Finset.empty_union, State.alloc, State.push, hst1Len, stC, store2,
            allocC1, eC1]
        simp only [Formats.MMB.run, Formats.MMB.step, stB, h0ext, State.push, Bind.bind, Option.bind]
        change (Formats.MMB.step expMMBTables .assertion
          { stB with stack := .expr eA :: .expr eA :: stB.stack } (.term 3)).bind
          (fun s => Formats.MMB.run expMMBTables .assertion s []) = some stC
        rw [hstepC]
        rfl
      have hrunD : Formats.MMB.step expMMBTables .assertion stC (.thmSave 1) = some stD := by
        unfold Formats.MMB.step stepThm
        have hdisj : thmArgsDisjoint [expLevelType, expObjType, expObjType, expObjType]
            [expLevelType, expObjType, expObjType, expObjType] = true := by decide
        have hfits4 : (([expLevelType, expObjType, expObjType, expObjType].zip
            [expLevelType, expObjType, expObjType, expObjType]).all fun p => p.1.fits p.2) = true := by decide
        have hu1 : unifyRun store2 .apply
            ⟨[eC1], [(eL, false), (eA, false), (eA, false), (eA, false)],
              [.proof eC, .proof eC], st.hyps⟩
            [.term 3, .term 1, .ref 0, .ref 1, .ref 3,
             .hyp, .term 3, .ref 0, .ref 2, .ref 3,
             .hyp, .term 3, .ref 0, .ref 1, .ref 2] =
            some ⟨[], [(eL, false), (eA, false), (eA, false), (eA, false)], [], st.hyps⟩ := by
          simp [unifyRun, unifyStep, unifyTerm, hC1get2, hL1get2, hCget2, allocC1, allocL1]
        simp only [↓reduceIte, expMMBTables, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Bind.bind, Option.bind, Pure.pure, stC, State.popExpr, State.pop, State.popExprs,
          State.typeOf, List.length_cons, List.length_nil, List.mapM_cons, List.mapM_nil,
          hL2type, hA2type, hfits4, hdisj, Bool.and_self, List.map_cons, List.map_nil, hu1,
          stD, List.append_assoc, List.cons_append, List.nil_append]
      have hstepRun : Formats.MMB.run expMMBTables .assertion st (expMMBStep k) = some stD := by
        change Formats.MMB.run expMMBTables .assertion st
          ([.ref (2 * k + 2), .ref (2 * k + 1), .ref 0, .ref 0, .ref 0, .ref (2 * k + 1)] ++
           ([.termSave 1] ++ ([.ref 0, .ref 0, .term 3] ++ [.thmSave 1]))) = some stD
        rw [mmb_run_append, hrunA, Option.bind_some, mmb_run_append]
        simp only [Formats.MMB.run, hrunB, Bind.bind, Option.bind]
        rw [mmb_run_append, hrunC, Option.bind_some]
        simp [Formats.MMB.run, hrunD]
      refine ⟨stD, eA, eL1, eC1, hstepRun, rfl, hhyps, by simp [stD, hlen]; omega,
        getElem?_append_of_some h0, ?_, ?_, ?_⟩
      · rw [List.getElem?_append_right (by omega)]
        have : 2 * (k + 1) + 1 - st.heap.length = 0 := by omega
        simp [this]
      · rw [List.getElem?_append_right (by omega)]
        have : 2 * (k + 1) + 2 - st.heap.length = 1 := by omega
        simp [this]
      · exact ⟨hAget2, .succ (expLevelRep_mono (expLevelRep_mono hLv)) hL1get2, hC1get2⟩

/-- `expMMBStream k` is accepted by BOTH `Systems.MM0.streamChecker expMMBTables` AND
`Systems.MM0Proofs.running expMMBTables (fun _ => true)` for ALL `k : Nat`. -/
theorem expMMBStream_accepted (k : Nat) :
    (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry k) (expMMBStream k) = true ∧
    (Systems.MM0Proofs.running expMMBTables (fun _ => true)).check (expMMBEntry k) (expMMBStream k) = true := by
  obtain ⟨st, eA, eL, eC, hrun, hstk, hhyps, _, _, _, _, hA, hLv, hCh⟩ := expMMBStream_run k
  have hunify : unifyRun st.store .statement ⟨[eC], [], [], []⟩ (expMMBEntry k).unify =
      some ⟨[], [], [], []⟩ := by
    simp only [expMMBEntry, unifyRun, unifyStep, unifyTerm, hCh, Bool.false_eq_true, ↓reduceIte,
      Bind.bind, Option.bind, List.append_nil]
    rw [unifyRun_expLevelRep hLv [eA, eA] [] [] [] [.term 2, .term 2]]
    rw [ExpARep] at hA
    simp [unifyRun, unifyStep, unifyTerm, hA]
  have hchk : (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry k) (expMMBStream k) = true := by
    unfold Systems.MM0.streamChecker
    dsimp only
    rw [checkAssertion_of_run expMMBTables (expMMBEntry k) (expMMBStream k) false
      ⟨[], [], [], [], 0, 0⟩ st rfl hrun]
    simp only [finishAssertion, hstk, hhyps, State.typeOf, hCh, expMMBTables, expPropType,
      Option.map_some, Option.bind_some, List.getElem?_cons_zero, Option.getD_some, Bool.true_and]
    have hargs0 : List.map (fun x => (x, false)) (List.range (expMMBEntry k).args.length) = [] := rfl
    rw [hargs0, hunify]
    rfl
  exact ⟨hchk, by rw [Systems.MM0Proofs.running_check]; exact hchk⟩

/-- Decoded MM0 kernel environment corresponding to `expMMBTables` (0 ambient axioms). -/
def expMMBKernelTerms : TermSignature
  | 0 => some (mkRegularTermDecl [] 1)
  | 1 => some (mkRegularTermDecl [1] 1)
  | 2 => some (mkRegularTermDecl [] 2)
  | 3 => some (mkRegularTermDecl [1, 2, 2] 0)
  | _ => none

def expMMBKernelTheorems : TheoremSignature
  | 0 => some ⟨[.regular 2 ∅, .regular 2 ∅], [],
      Preterm.applyArgs (.term 3) [.term 0, .var 0, .var 1]⟩
  | 1 => some ⟨[.regular 1 ∅, .regular 2 ∅, .regular 2 ∅, .regular 2 ∅],
      [ Preterm.applyArgs (.term 3) [.var 0, .var 1, .var 2]
      , Preterm.applyArgs (.term 3) [.var 0, .var 2, .var 3] ],
      Preterm.applyArgs (.term 3) [.app (.term 1) (.var 0), .var 1, .var 3]⟩
  | _ => none

def expMMBKernelScope : BorrowedProofCursor.Scope where
  signature := expMMBKernelTerms
  definitions := fun _ => none
  theorems := expMMBKernelTheorems
  context := []
  hypotheses := []

theorem expMMBTables_kernelDeclarations :
    MeTTa.ExecutedSoundness.KernelDeclarations expMMBKernelTerms (fun _ => none)
      expMMBKernelTheorems expMMBTables where
  terms term entry found := by
    match term, found with
    | 0, found | 1, found | 2, found | 3, found =>
      simp [expMMBTables] at found
      subst found
      exact ⟨_, none, by decide +kernel, rfl⟩
    | _ + 4, found => simp [expMMBTables] at found
  definitions term entry commands found valued := by
    match term, found with
    | 0, found | 1, found | 2, found | 3, found =>
      simp [expMMBTables] at found; subst found; simp at valued
    | _ + 4, found => simp [expMMBTables] at found
  theorems index entry found := by
    match index, found with
    | 0, found | 1, found =>
      simp [expMMBTables] at found
      subst found
      exact ⟨_, by decide +kernel, rfl⟩
    | _ + 2, found => simp [expMMBTables] at found
  arities term declaration found := by
    match term, found with
    | 0, found | 1, found | 2, found | 3, found =>
      simp [expMMBKernelTerms] at found; subst found; rfl
    | _ + 4, found => simp [expMMBKernelTerms] at found

/-- **Unconditional exponential lower bound on EVERY tree-shaped `ProofWitness` in
`expMMBKernelScope`**: every accepted `ProofWitness` of `Chain (Succ^k Zero) x y` has
`Cost.proofSize w ≥ 2 ^ (k + 1) - 1`. -/
theorem expMMBKernel_every_proofWitness_size :
    ∀ (k : Nat) (x y : Preterm) (w : ProofWitness),
      ProofWitness.Checks expMMBKernelTerms (fun _ => none) expMMBKernelTheorems [] [] w
        (Preterm.applyArgs (.term 3) [expMMBLevelPreterm k, x, y]) →
      2 ^ (k + 1) - 1 ≤ Cost.proofSize w
  | 0, _, _, w, _ => by
      cases w <;> simp [Cost.proofSize]
  | k + 1, _, _, .hyp _, h => by
      cases h with | hyp hg => simp at hg
  | k + 1, x, y, .conversion cw child, h => by
      cases h with
      | conversion hconv hchild =>
          have hsame := Converts.eq_of_no_definitions (fun _ => rfl) hconv.derives
          have hsub := expMMBKernel_every_proofWitness_size (k + 1) x y child (hsame ▸ hchild)
          simp only [Cost.proofSize]
          omega
  | k + 1, x, y, .theoremApp idx args children, h => by
      generalize he : Preterm.applyArgs (.term 3) [expMMBLevelPreterm (k + 1), x, y] = e at h
      cases h with
      | @theoremApp _ decl _ _ inst hknown hinst hcl =>
          rcases inst with ⟨instHyps, instConcl⟩
          match idx, hknown with
          | 0, hknown =>
              simp only [expMMBKernelTheorems, Option.some.injEq] at hknown
              subst hknown
              have hc := hinst.conclusion
              rw [← he] at hc
              simp only [Preterm.applyArgs, expMMBLevelPreterm] at hc
              cases hc with
              | app hf _ =>
                  cases hf with
                  | app hf' _ =>
                      cases hf' with
                      | app _ harg => cases harg
          | 1, hknown =>
              simp only [expMMBKernelTheorems, Option.some.injEq] at hknown
              subst hknown
              have hlen := hinst.admissible.length_eq
              match args, hlen with
              | [a0, a1, a2, a3], _ =>
                  have hc := hinst.conclusion
                  rw [← he] at hc
                  have hhs := hinst.hypotheses
                  simp only [Preterm.applyArgs, expMMBLevelPreterm] at hc
                  cases hc with
                  | app hf ha3 =>
                      cases hf with
                      | app hf' ha1 =>
                          cases hf' with
                          | app ht hsucc =>
                              cases ht
                              cases hsucc with
                              | app ht1 ha0 =>
                                  cases ht1
                                  cases ha0 with
                                  | var h0 =>
                                      cases ha1 with
                                      | var h1 =>
                                          cases ha3 with
                                          | var h3 =>
                                              simp [Substitution.ofList] at h0 h1 h3
                                              cases h0; cases h1; cases h3
                                              cases hhs with
                                              | @cons _ p1 _ _ hp1 hhs' =>
                                                  cases hhs' with
                                                  | @cons _ p2 _ _ hp2 hnil =>
                                                      cases hnil
                                                      have he1 : p1 = Preterm.applyArgs (.term 3)
                                                          [expMMBLevelPreterm k, x, a2] := by
                                                        have hsub : Preterm.Substitutes
                                                            (Substitution.ofList [expMMBLevelPreterm k, x, a2, y])
                                                            (Preterm.applyArgs (.term 3) [.var 0, .var 1, .var 2])
                                                            (Preterm.applyArgs (.term 3) [expMMBLevelPreterm k, x, a2]) :=
                                                          .app (.app (.app (.term 3) (.var rfl)) (.var rfl)) (.var rfl)
                                                        exact hp1.deterministic hsub
                                                      have he2 : p2 = Preterm.applyArgs (.term 3)
                                                          [expMMBLevelPreterm k, a2, y] := by
                                                        have hsub : Preterm.Substitutes
                                                            (Substitution.ofList [expMMBLevelPreterm k, x, a2, y])
                                                            (Preterm.applyArgs (.term 3) [.var 0, .var 2, .var 3])
                                                            (Preterm.applyArgs (.term 3) [expMMBLevelPreterm k, a2, y]) :=
                                                          .app (.app (.app (.term 3) (.var rfl)) (.var rfl)) (.var rfl)
                                                        exact hp2.deterministic hsub
                                                      cases hcl with
                                                      | cons hc1 hcl' =>
                                                          cases hcl' with
                                                          | cons hc2 hcnil =>
                                                              cases hcnil
                                                              rw [he1] at hc1
                                                              rw [he2] at hc2
                                                              have hs1 := expMMBKernel_every_proofWitness_size k x a2 _ hc1
                                                              have hs2 := expMMBKernel_every_proofWitness_size k a2 y _ hc2
                                                              simp only [Cost.proofSize, Cost.proofSizes]
                                                              have hpos : 1 ≤ 2 ^ (k + 1) :=
                                                                Nat.one_le_pow _ _ (by decide)
                                                              have hpow : 2 ^ (k + 1 + 1) =
                                                                  2 ^ (k + 1) + 2 ^ (k + 1) := by
                                                                rw [Nat.pow_succ]; omega
                                                              omega
          | _ + 2, hknown => simp [expMMBKernelTheorems] at hknown
termination_by k _ _ w _ => (k, sizeOf w)

/-- **Main Pillar 3B Theorem (Exponential Separation: Linear `O(k)` MMB Heap Stream vs
Exponential `≥ 2 ^ k` Tree `ProofWitness`)**:
For EVERY `k : Nat`, over fixed `k`-independent tables:
1. `expMMBStream k` has exact length `11 * k + 7` and is accepted by BOTH
   `Systems.MM0.streamChecker expMMBTables` AND `Systems.MM0Proofs.running`;
2. EVERY accepted tree-shaped `ProofWitness` of `encodePattern (expClaim k)` in
   `gsltScope expCorpus` has `Cost.proofSize ≥ 2 ^ (k + 1) - 1 ≥ 2 ^ k`;
3. EVERY accepted tree-shaped `ProofWitness` of `expMMBClaimPreterm k` in the EXACT SAME
   MM0 theory (`expMMBKernelScope`) ALSO has `Cost.proofSize ≥ 2 ^ (k + 1) - 1 ≥ 2 ^ k`. -/
theorem exp_mmb_linear_vs_proofWitness_exponential (k : Nat) :
    (expMMBStream k).length = 11 * k + 7 ∧
    (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry k) (expMMBStream k) = true ∧
    (Systems.MM0Proofs.running expMMBTables (fun _ => true)).check (expMMBEntry k) (expMMBStream k) = true ∧
    (∀ w : ProofWitness,
      (Systems.MM0.checker (gsltScope expCorpus)).check (encodePattern (expClaim k)) w = true →
      2 ^ (k + 1) - 1 ≤ Cost.proofSize w ∧ 2 ^ k ≤ Cost.proofSize w) ∧
    (∀ w : ProofWitness,
      (Systems.MM0.checker expMMBKernelScope).check (expMMBClaimPreterm k) w = true →
      2 ^ (k + 1) - 1 ≤ Cost.proofSize w ∧ 2 ^ k ≤ Cost.proofSize w) := by
  have ⟨hchk, hrun⟩ := expMMBStream_accepted k
  have hpow : 2 ^ k ≤ 2 ^ (k + 1) - 1 := by
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
    have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  refine ⟨expMMBStream_length k, hchk, hrun, ?_, ?_⟩
  · intro w ok
    have hle := readBackGSLTMM0_size_le expCorpus (expClaim k) w ok
    have ⟨heq, _⟩ := GSLTProofs.expClaim_every_derivation_size k (readBackGSLTMM0 expCorpus (expClaim k) w ok)
    omega
  · intro w ok
    have hle := expMMBKernel_every_proofWitness_size k (.term 2) (.term 2) w
      (Systems.MM0.checker_check_iff.mp ok)
    omega

end SharedDagMMBStreams

/-! ## Section 4: Explicitly flagged structural mismatches (proved theorems & separating controls) -/

section StructuralMismatches

open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open Mettapedia.GSLT.LanguageDef.BindingLayout.Controls (expr pair vac grammar joint unused)
open Mettapedia.GSLT.LanguageDef.QDagPresentation.Controls (T bodyVar bodyVac jointTerm)
open Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource

/-! ### Discrete `BindingCodec` for the real higher-order signature `QDagPresentation.Controls.S` -/

def encTypeExprNat : TypeExpr → Nat
  | .base s => Nat.pair 0 (encStringNat s) + 1
  | .arrow a b => Nat.pair 1 (Nat.pair (encTypeExprNat a) (encTypeExprNat b)) + 1
  | .multiBinder a => Nat.pair 2 (encTypeExprNat a) + 1
  | .collection ct a => Nat.pair 3 (Nat.pair (encCollTypeNat ct) (encTypeExprNat a)) + 1

def decTypeExprNat? : Nat → Option TypeExpr
  | 0 => none
  | m + 1 =>
      match (Nat.unpair m).1 with
      | 0 => some (.base (decStringNat (Nat.unpair m).2))
      | 1 =>
          match decTypeExprNat? (Nat.unpair (Nat.unpair m).2).1,
                decTypeExprNat? (Nat.unpair (Nat.unpair m).2).2 with
          | some a, some b => some (.arrow a b)
          | _, _ => none
      | 2 => (decTypeExprNat? (Nat.unpair m).2).map .multiBinder
      | 3 =>
          (decCollTypeNat? (Nat.unpair (Nat.unpair m).2).1).bind fun ct =>
            (decTypeExprNat? (Nat.unpair (Nat.unpair m).2).2).map (.collection ct)
      | _ => none
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
  · exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
  · exact Nat.lt_succ_of_le (Nat.le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))

theorem decTypeExprNat?_enc (t : TypeExpr) : decTypeExprNat? (encTypeExprNat t) = some t := by
  induction t with
  | base s =>
      rw [encTypeExprNat, decTypeExprNat?]
      simp [Nat.unpair_pair, decStringNat_encStringNat]
  | arrow a b iha ihb =>
      rw [encTypeExprNat, decTypeExprNat?]
      simp [Nat.unpair_pair, iha, ihb]
  | multiBinder a iha =>
      rw [encTypeExprNat, decTypeExprNat?]
      simp [Nat.unpair_pair, iha]
  | collection ct a iha =>
      rw [encTypeExprNat, decTypeExprNat?]
      simp [Nat.unpair_pair, decCollTypeNat?_encCollTypeNat, iha]

private theorem grammar_pair_params_unique {ar : List (List TypeExpr × TypeExpr)}
    (ps : BindingSyntax.ParameterScopes pair.params ar) :
    HEq ps
      (BindingSyntax.ParameterScopes.cons (.abstractionBase (some "x") "p" "Expr")
        (.cons (.abstractionBase (some "y") "q" "Expr") .nil)) ∧
    ar = [([expr], expr), ([expr], expr)] := by
  cases ps with
  | cons p1 rest1 =>
      cases p1 with
      | abstractionBase =>
          cases rest1 with
          | cons p2 rest2 =>
              cases p2 with
              | abstractionBase =>
                  cases rest2 with
                  | nil => exact ⟨HEq.rfl, rfl⟩

private theorem grammar_vac_params_unique {ar : List (List TypeExpr × TypeExpr)}
    (ps : BindingSyntax.ParameterScopes vac.params ar) :
    HEq ps BindingSyntax.ParameterScopes.nil ∧ ar = [] := by
  cases ps with
  | nil => exact ⟨HEq.rfl, rfl⟩

theorem grammar_no_collectionConstructor
    {rule : Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule} (hmem : rule ∈ grammar.terms)
    {pName : String} {kind : CollType} {elemTy : TypeExpr}
    (hshape : rule.bareParams = [.simple pName (.collection kind elemTy)]) : False := by
  simp only [grammar, Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.empty,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> simp [pair, vac, Mettapedia.OSLF.MeTTaIL.Syntax.GrammarRule.bareParams] at hshape

def encQDOp : {s : QDagPresentation.Controls.S.Srt} → QDagPresentation.Controls.S.Op s → Nat
  | _, .constructor rule _ _ _ => if rule = pair then Nat.pair 0 0 else Nat.pair 1 0
  | _, .collectionConstructor _ hmem _ _ _ hshape _ =>
      False.elim (grammar_no_collectionConstructor hmem hshape)
  | _, .lambda d c => Nat.pair 2 (Nat.pair (encTypeExprNat d) (encTypeExprNat c))
  | _, .multiLambda d c cnt =>
      Nat.pair 3 (Nat.pair (encTypeExprNat d) (Nat.pair (encTypeExprNat c) cnt))
  | _, .subst d c => Nat.pair 4 (Nat.pair (encTypeExprNat d) (encTypeExprNat c))
  | _, .collection ct el cnt =>
      Nat.pair 5 (Nat.pair (encCollTypeNat ct) (Nat.pair (encTypeExprNat el) cnt))

def decQDOp? (s : QDagPresentation.Controls.S.Srt) (n : Nat) :
    Option (QDagPresentation.Controls.S.Op s) :=
  let p := Nat.unpair n
  match p.1 with
  | 0 => if h : s = expr then some (h ▸ joint.op) else none
  | 1 => if h : s = expr then some (h ▸ unused.op) else none
  | 2 =>
      let dc := Nat.unpair p.2
      (decTypeExprNat? dc.1).bind fun d =>
        (decTypeExprNat? dc.2).bind fun c =>
          if h : s = .arrow d c then some (h ▸ .lambda d c) else none
  | 3 =>
      let dcc := Nat.unpair p.2
      let cc := Nat.unpair dcc.2
      (decTypeExprNat? dcc.1).bind fun d =>
        (decTypeExprNat? cc.1).bind fun c =>
          if h : s = .arrow (.multiBinder d) c then some (h ▸ .multiLambda d c cc.2) else none
  | 4 =>
      let dc := Nat.unpair p.2
      (decTypeExprNat? dc.1).bind fun d =>
        (decTypeExprNat? dc.2).bind fun c =>
          if h : s = c then some (h ▸ .subst d c) else none
  | 5 =>
      let cec := Nat.unpair p.2
      let ec := Nat.unpair cec.2
      (decCollTypeNat? cec.1).bind fun ct =>
        (decTypeExprNat? ec.1).bind fun el =>
          if h : s = .collection ct el then some (h ▸ .collection ct el ec.2) else none
  | _ => none

/-- Faithful discrete `BindingCodec` for the real higher-order binding signature
`QDagPresentation.Controls.S` (`BindingLayout.Controls.grammar`). -/
def qdControlsCodec : BindingCodec QDagPresentation.Controls.S where
  encSrt := encTypeExprNat
  decSrt? := decTypeExprNat?
  dec_encSrt := decTypeExprNat?_enc
  encOp := encQDOp
  decOp? := decQDOp?
  dec_encOp := by
    intro s op
    cases op with
    | constructor rule hmem hord hps =>
        simp only [grammar, Mettapedia.OSLF.MeTTaIL.Syntax.LanguageDef.Source.empty,
          List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · obtain ⟨hheq, har⟩ := grammar_pair_params_unique hps
          subst har
          obtain rfl : hps = .cons (.abstractionBase (some "x") "p" "Expr")
              (.cons (.abstractionBase (some "y") "q" "Expr") .nil) := eq_of_heq hheq
          have hcat : pair.category = "Expr" := rfl
          simp [encQDOp, decQDOp?, Nat.unpair_pair, joint, expr, hcat]
        · have hne : vac ≠ pair := by decide
          obtain ⟨hheq, har⟩ := grammar_vac_params_unique hps
          subst har
          obtain rfl : hps = .nil := eq_of_heq hheq
          have hcat : vac.category = "Expr" := rfl
          simp [encQDOp, decQDOp?, hne, Nat.unpair_pair, unused, expr, hcat]
    | collectionConstructor _ hmem _ _ _ hshape _ =>
        exact False.elim (grammar_no_collectionConstructor hmem hshape)
    | lambda d c =>
        simp [encQDOp, decQDOp?, Nat.unpair_pair, decTypeExprNat?_enc]
    | multiLambda d c cnt =>
        simp [encQDOp, decQDOp?, Nat.unpair_pair, decTypeExprNat?_enc]
    | subst d c =>
        simp [encQDOp, decQDOp?, Nat.unpair_pair, decTypeExprNat?_enc]
    | collection ct el cnt =>
        simp [encQDOp, decQDOp?, Nat.unpair_pair, decCollTypeNat?_encCollTypeNat, decTypeExprNat?_enc]

/-! ### Mismatch 1: Native HO GSLT α-invariance vs MM0 bound-variable-name sensitivity -/

/-- **Structural Mismatch 1 (Native α-invariance vs MM0 bound-variable-name sensitivity)**:
1. On `QDagPresentation.Controls.T`, the α-equivalent higher-order terms `jointTerm 42` and
   `jointTerm 108` have identical nameless core (`eraseLayout` and `encodeCoreTerm`), satisfy
   `Nominal.AlphaEq`, and are provably equal in `eqScope qdControlsCodec T []` via an explicit
   MM0 `ConvWitness.unfold` conversion step.
2. Yet their name-preserving MM0 lowerings are syntactically distinct
   (`encodeLayoutTerm qdControlsCodec (jointTerm 42) ≠ encodeLayoutTerm qdControlsCodec (jointTerm 108)`),
   and WITHOUT `eqDefinitions` (`eqScopeNoDefs`), MM0 REFUSES to derive their equality!
3. Independently, on MM0's own first-order logic table (`Adequacy.MM0LogicSource.SmallTable`),
   MM0's kernel refuses to derive `G` from `all 0 (P (.var 0))` for EVERY dummy-variable list
   `ds` (`SmallTable.not_derived ds`), whereas native α-renaming makes `G` provable
   (`SmallTable.provable_with_renaming`). -/
theorem mismatch1_alpha_invariance_vs_mm0_bound_names :
    jointTerm 42 ≠ jointTerm 108 ∧
    (jointTerm 42).eraseLayout = (jointTerm 108).eraseLayout ∧
    encodeCoreTerm qdControlsCodec (jointTerm 42).eraseLayout =
      encodeCoreTerm qdControlsCodec (jointTerm 108).eraseLayout ∧
    encodeLayoutTerm qdControlsCodec (jointTerm 42) ≠
      encodeLayoutTerm qdControlsCodec (jointTerm 108) ∧
    Mettapedia.OSLF.Binding.Nominal.AlphaEq ((jointTerm 42).toRaw .nil) ((jointTerm 108).toRaw .nil) ∧
    (∃ w : ProofWitness,
      (Systems.MM0.checker (eqScope qdControlsCodec T [])).check
        (encodeHypScopedEq qdControlsCodec ⟨[], GSLTProofs.Controls.eqJoint42To108⟩) w = true) ∧
    (¬ Kernel.Derives eqTermSignature (fun _ => none) (eqTheorems qdControlsCodec T []) [] []
        (encodeHypScopedEq qdControlsCodec ⟨[], GSLTProofs.Controls.eqJoint42To108⟩)) ∧
    (∀ ds : List Nat,
      ¬ Kernel.Derives SmallTable.table.termSignature SmallTable.table.definitionSignature
          SmallTable.table.theoremSignature ([.bound SmallTable.nat] ++ ds.map .bound)
          [SmallTable.all 0 (SmallTable.P (.var 0))] SmallTable.G) ∧
    Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Provable SmallTable.table
      [.bound SmallTable.nat] [SmallTable.all 0 (SmallTable.P (.var 0))] SmallTable.G := by
  have hneTerm : jointTerm 42 ≠ jointTerm 108 :=
    QDagPresentation.LayoutTerm.app_ne_of_names_ne joint.op (fun h => by cases h) _
  have hneEnc : encodeLayoutTerm qdControlsCodec (jointTerm 42) ≠
      encodeLayoutTerm qdControlsCodec (jointTerm 108) :=
    fun heq => hneTerm (encodeLayoutTerm_injective qdControlsCodec heq)
  have halphaRaw : Mettapedia.OSLF.Binding.Nominal.AlphaEq
      ((jointTerm 42).toRaw .nil) ((jointTerm 108).toRaw .nil) := by
    have hd : ∀ n, (jointTerm n).DistinctScopes .nil := fun n =>
      ⟨List.nodup_nil, List.nodup_singleton _, ⟨List.nodup_singleton _, trivial⟩, trivial⟩
    have hder : Mettapedia.Logic.Derives (GSLTProofs.ScopedEqRule T [])
        ⟨[], GSLTProofs.Controls.eqJoint42To108⟩ :=
      .node [] _ (.alpha [] joint.op
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
        (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
        (.cons bodyVar (.cons bodyVac .nil))) (by intro _ h; cases h)
    exact GSLTProofs.scopedEq_alphaEq_sound hder .nil (hd 42) (hd 108)
  let dAlpha : ScopedEqDerivation T [] ⟨[], GSLTProofs.Controls.eqJoint42To108⟩ :=
    .alpha [] joint.op
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
      (.cons bodyVar (.cons bodyVac .nil))
  have hnoDefs : ¬ Kernel.Derives eqTermSignature (fun _ => none) (eqTheorems qdControlsCodec T []) [] []
      (encodeHypScopedEq qdControlsCodec ⟨[], GSLTProofs.Controls.eqJoint42To108⟩) := by
    intro hder
    have hsame := eqScopeNoDefs_pure_forces_syntactic_eq qdControlsCodec hder (fun _ hm => by cases hm)
    exact hneTerm hsame
  exact ⟨hneTerm, rfl, rfl, hneEnc, halphaRaw,
    ⟨compileEq qdControlsCodec dAlpha, compileEq_accepted qdControlsCodec dAlpha⟩,
    hnoDefs, SmallTable.not_derived, SmallTable.provable_with_renaming⟩

/-! ### Mismatch 2: Q-DAG `TAKE` slot reclamation vs MM0 append-only heap (`HeapGrowth`) -/

/-- **General MMB append-only heap monotonicity**: across ANY successful MMB run, the heap
can ONLY grow by appending — never freeing or reusing a slot. -/
theorem mmb_run_heap_append (tables : Tables) (mode : Mode) :
    ∀ (s : Formats.MMB.State) (cmds : List ProofCmd) (u : Formats.MMB.State),
      Formats.MMB.run tables mode s cmds = some u →
      ∃ tail, u.heap = s.heap ++ tail ∧
        u.heap.length = s.heap.length + (cmds.map ProofCmd.heapGrowth).sum
  | s, [], u, h => by
      simp only [Formats.MMB.run, Option.some.injEq] at h
      subst h
      exact ⟨[], (List.append_nil _).symm, by simp⟩
  | s, c :: cs, u, h => by
      simp only [Formats.MMB.run, Bind.bind, Option.bind] at h
      cases hstep : Formats.MMB.step tables mode s c with
      | none => simp [hstep] at h
      | some mid =>
          simp only [hstep] at h
          obtain ⟨t1, hheap1, hlen1⟩ := Formats.MMB.step_heap_append hstep
          obtain ⟨t2, hheap2, hlen2⟩ := mmb_run_heap_append tables mode mid cs u h
          refine ⟨t1 ++ t2, by rw [hheap2, hheap1, List.append_assoc], ?_⟩
          have hmidLen : mid.heap.length = s.heap.length + c.heapGrowth := by
            rw [hheap1, List.length_append, hlen1]
          simp only [List.map_cons, List.sum_cons]
          omega

/-- **Structural Mismatch 2 (Q-DAG `TAKE` slot reclamation vs MM0 append-only heap)**:
For EVERY `k : Nat`, on the shared doubling family `expCorpus`:
1. Q-DAG `GSLTProofs.expRows k` reclaims slot `0` via `TAKE 0` at every step, achieving
   constant live peak bank width `livePeak () = 1`, `final.width () = 1`, and `final.clear`!
2. By contrast, MM0's heap-shared binary stream `expMMBStream k` runs monotonically to a final
   state whose append-only heap has exact length `2 * k + 3 ≥ k + 1` (never reclaiming a slot),
   and ANY MMB run with `≥ k + 1` heap-allocating instructions ends with `u.heap.length ≥ k + 1`! -/
theorem mismatch2_take_reclamation_vs_mmb_append_only_heap (k : Nat) :
    (∃ z, summarize (Store.empty : GSLTProofs.Memory)
        (GSLTProofs.rowsActions (GSLTProofs.expRows k) ++ [Action.input ((), .take 0)]) = some z ∧
      z.livePeak () = 1 ∧ z.final.width () = 1 ∧ z.final.clear) ∧
    (∃ st, Formats.MMB.run expMMBTables .assertion ⟨[], [], [], [], 0, 0⟩ (expMMBStream k) = some st ∧
      st.heap.length = 2 * k + 3 ∧ k + 1 ≤ st.heap.length) ∧
    (∀ (tables : Tables) (mode : Mode) (s u : Formats.MMB.State) (cmds : List ProofCmd),
      Formats.MMB.run tables mode s cmds = some u →
      k + 1 ≤ (cmds.map ProofCmd.heapGrowth).sum →
      k + 1 ≤ u.heap.length) := by
  have ⟨_, _, hfront, _, _, _⟩ := GSLTProofs.exponential_sharing_separation k (fun _ _ _ => 1)
  obtain ⟨st, _, _, _, hrun, _, _, hlen, _, _, _, _⟩ := expMMBStream_run k
  refine ⟨hfront, ⟨st, hrun, hlen, by omega⟩, ?_⟩
  intro tables mode s u cmds hrunU hgrow
  obtain ⟨_, _, hlenU⟩ := mmb_run_heap_append tables mode s cmds u hrunU
  omega

/-! ### Mismatch 3: Local hypothesis reference (`hyp`) vs MM0 bound/regular variable & DV discipline -/

/-- Dedicated MM0 scope isolating bound-sort, disjoint-variable (DV), and bound-aliasing checks:
- Sort `0` (`wff`), Sort `1` (`nat`).
- Terms: `0 : wff` (`ok`), `1 : nat` (`zero`), `2 : (nat) → wff` (`pred`).
- Theorem `0`: `{x y : nat} (p : wff) ⊢ ok` where `p` has empty dependencies `deps = ∅`. -/
def dvTermSignature : TermSignature
  | 0 => some (mkRegularTermDecl [] 0)
  | 1 => some (mkRegularTermDecl [] 1)
  | 2 => some (mkRegularTermDecl [1] 0)
  | _ => none

def dvTheorems : TheoremSignature
  | 0 => some ⟨[.bound 1, .bound 1, .regular 0 ∅], [], .term 0⟩
  | _ => none

def dvScope : BorrowedProofCursor.Scope where
  signature := dvTermSignature
  definitions := fun _ => none
  theorems := dvTheorems
  context := [.bound 1, .bound 1]
  hypotheses := []

/-- **Structural Mismatch 3 (Local hypothesis reference vs MM0 bound/regular + DV discipline)**:
1. Honest local hypotheses lowered into MM0's `scope.hypotheses` (`ProofWitness.hyp 0`) are
   ACCEPTED cleanly, and `Kernel.Derives.replaceHypotheses` cuts them cleanly; meanwhile an
   object binder in `scope.context` (`[.bound eqTermSort]`) with `scope.hypotheses = []` CANNOT
   justify `ProofWitness.hyp 0` (`= false`).
2. Conversely, MM0's bound/regular + DV discipline in `dvScope` accepts the disjoint well-formed
   instance `[.var 0, .var 1, .term 0]`, while REFUSING:
   - a non-bound term `.term 1` in a `.bound` slot,
   - a DV violation `.app (.term 2) (.var 0)` (depending on bound var `0`) in a regular slot with `deps = ∅`,
   - bound-variable aliasing `[.var 0, .var 0, .term 0]` in two `.bound` slots. -/
theorem mismatch3_local_hyp_vs_mm0_bound_regular_dv :
    let hypExpr := encodeHypScopedEq qdControlsCodec ⟨[], GSLTProofs.Controls.eqJoint42To108⟩
    let scopeWithHyp : BorrowedProofCursor.Scope :=
      { eqScope qdControlsCodec T [] with hypotheses := [hypExpr] }
    let scopeWithObjBinder : BorrowedProofCursor.Scope :=
      { eqScope qdControlsCodec T [] with context := [.bound eqTermSort], hypotheses := [] }
    (Systems.MM0.checker scopeWithHyp).check hypExpr (.hyp 0) = true ∧
    Kernel.Derives eqTermSignature eqDefinitions (eqTheorems qdControlsCodec T []) [] [] hypExpr ∧
    (Systems.MM0.checker scopeWithObjBinder).check hypExpr (.hyp 0) = false ∧
    (Systems.MM0.checker dvScope).check (.term 0) (.theoremApp 0 [.var 0, .var 1, .term 0] []) = true ∧
    (Systems.MM0.checker dvScope).check (.term 0) (.theoremApp 0 [.term 1, .var 1, .term 0] []) = false ∧
    (Systems.MM0.checker dvScope).check (.term 0)
      (.theoremApp 0 [.var 0, .var 1, .app (.term 2) (.var 0)] []) = false ∧
    (Systems.MM0.checker dvScope).check (.term 0) (.theoremApp 0 [.var 0, .var 0, .term 0] []) = false := by
  intro hypExpr scopeWithHyp scopeWithObjBinder
  let dAlpha : ScopedEqDerivation T [] ⟨[], GSLTProofs.Controls.eqJoint42To108⟩ :=
    .alpha [] joint.op
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
      (.cons bodyVar (.cons bodyVac .nil))
  have hcut : Kernel.Derives eqTermSignature eqDefinitions (eqTheorems qdControlsCodec T []) [] [] hypExpr :=
    Kernel.Derives.replaceHypotheses
      (fun _ hm => by
        obtain rfl := List.mem_singleton.mp hm
        exact (compileEq_checks qdControlsCodec dAlpha).derives)
      (.hypothesis List.mem_cons_self)
  refine ⟨?_, hcut, ?_, ?_, ?_, ?_, ?_⟩
  · exact Systems.MM0.checker_check_iff.mpr (.hyp rfl)
  · simp [Systems.MM0.checker, ProofWitness.check, ProofWitness.proof?, scopeWithObjBinder]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end StructuralMismatches

/-! ## Section 5: Rich positive and negative controls (zero `native_decide`, zero `sorry`) -/

section Controls

open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.BindingLayout.Controls (expr joint)
open Mettapedia.GSLT.LanguageDef.QDagPresentation.Controls (T bodyVar bodyVac jointTerm)

/-! ### Positive Control 1: `GSLTCalculus.Controls` (`path` A→B→C and shared `loop`) exported to
BOTH MM0 `ProofWitness` (`MM0.checker` + `MM0.readBack` + `readBackGSLTMM0`) AND heap-shared
MMB streams (`MM0.streamChecker` + `MM0Proofs.running`) -/

theorem corpus_path_and_loop_mm0_positive :
    let pathClaim := judgmentPath theoryData aData cData
    let loopClaim := judgmentPath theoryData aData aData
    -- (1) `path` (A→B→C) exported to `ProofWitness` with `MM0.checker`, `MM0.readBack`, and exact `stepProof` read-back
    (∃ (w : ProofWitness) (ok : (Systems.MM0.checker (gsltScope corpus)).check (encodePattern pathClaim) w = true),
      (readBackGSLTMM0 corpus pathClaim w ok).erase = stepProof ∧
      ∃ d : JudgmentDerivation.Derivation (Systems.MM0.signature (gsltScope corpus)) (encodePattern pathClaim),
        (Systems.MM0.readBack (gsltScope corpus)).read (encodePattern pathClaim) w ok = d) ∧
    -- (2) `path` (A→B→C) exported from Q-DAG rows to heap-shared MMB stream (`MM0.streamChecker` + `MM0Proofs.running`)
    (∃ (nodes : List GSLTDagNode) (rootId : Nat) (stream : List ProofCmd),
      ValidGSLTDag corpus nodes ∧ nodes.length = 3 ∧
      stream = compileDagNodeToMMB nodes rootId ∧ proofStepCount stream ≤ 5 ∧
      (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry pathClaim) stream = true ∧
      (Systems.MM0Proofs.running (gsltDagTables nodes) (fun _ => true)).check (dagRootEntry pathClaim) stream = true) ∧
    -- (3) Shared `loop` (A→A→A, `loopSharedRows`) exported to BOTH `ProofWitness` and heap-shared MMB stream
    (∃ (w : ProofWitness) (ok : (Systems.MM0.checker (gsltScope corpus)).check (encodePattern loopClaim) w = true),
      (readBackGSLTMM0 corpus loopClaim w ok).erase =
        .node GSLTProofs.Controls.stepAAAInst
          [.node GSLTProofs.Controls.edgeAAInst [], .node GSLTProofs.Controls.edgeAAInst []]) ∧
    (∃ (nodes : List GSLTDagNode) (rootId : Nat) (stream : List ProofCmd),
      ValidGSLTDag corpus nodes ∧ nodes.length = 2 ∧
      stream = compileDagNodeToMMB nodes rootId ∧ proofStepCount stream ≤ 4 ∧
      (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry loopClaim) stream = true ∧
      (Systems.MM0Proofs.running (gsltDagTables nodes) (fun _ => true)).check (dagRootEntry loopClaim) stream = true) := by
  intro pathClaim loopClaim
  -- (1) Path `ProofWitness`
  obtain ⟨dPath, hdPathErase⟩ :=
    G2_checkRaw_iff_exists_derivation_erases_to.mp GSLTCalculus.Controls.path_accepted
  let wPath := compileDerivation corpus dPath
  have hPathOk : (Systems.MM0.checker (gsltScope corpus)).check (encodePattern pathClaim) wPath = true :=
    compileDerivation_accepted corpus dPath
  have hPathRB : (readBackGSLTMM0 corpus pathClaim wPath hPathOk).erase = stepProof := by
    rw [readBackGSLTMM0_compileDerivation]; exact hdPathErase
  -- (2) Path Q-DAG → MMB stream (3 rows, 2 port reads ⇒ proofStepCount ≤ 5)
  have hChkAB : checkNode corpus GSLTProofs.Controls.edgeABInst []
      (judgmentEdge theoryData aData bData) = true := by
    simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      InferenceChecker.ruleId, GSLTProofs.Controls.edgeABInst, CalculusLanguageDef.lookupRule?,
      argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
      instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, theoryData,
      aData, bData, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  have hChkBC : checkNode corpus GSLTProofs.Controls.edgeBCInst []
      (judgmentEdge theoryData bData cData) = true := by
    simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      InferenceChecker.ruleId, GSLTProofs.Controls.edgeBCInst, CalculusLanguageDef.lookupRule?,
      argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
      instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, theoryData,
      bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  have hChkABC : checkNode corpus GSLTProofs.Controls.stepABCInst
      [judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData] pathClaim = true := by
    simp [checkNode, instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
      InferenceChecker.ruleId, GSLTProofs.Controls.stepABCInst, CalculusLanguageDef.lookupRule?,
      argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
      instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, judgmentPath,
      pathClaim, theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
  let pathRows : List (ProofRow Unit) :=
    [ ⟨[], ((), .push), GSLTProofs.Controls.edgeBCInst, judgmentEdge theoryData bData cData⟩
    , ⟨[], ((), .push), GSLTProofs.Controls.edgeABInst, judgmentEdge theoryData aData bData⟩
    , ⟨[((), .pop), ((), .pop)], ((), .push), GSLTProofs.Controls.stepABCInst, pathClaim⟩ ]
  have hPathRun : Layout.run (ruleWitness corpus) (Store.empty : GSLTProofs.Memory) pathRows =
      some ((Store.empty : GSLTProofs.Memory).write ((), .push) pathClaim) := by
    simp [pathRows, Layout.run, Store.fetch, Store.pop_push, hChkAB, hChkBC, hChkABC]
  have hPathRead : ((Store.empty : GSLTProofs.Memory).write ((), .push) pathClaim).read ((), .pop) =
      some (pathClaim, Store.empty) :=
    Store.pop_push (Store.empty : GSLTProofs.Memory) () pathClaim
  obtain ⟨nodesP, rootP, streamP, hvP, hlenP, _, hEqP, hchkP, hrunP, _, hstepP, _⟩ :=
    compileDag_stream_accepted_and_linear corpus pathRows hPathRun hPathRead
  have hlenP3 : nodesP.length = 3 := by simpa [pathRows] using hlenP
  have hstepP5 : proofStepCount streamP ≤ 5 := by
    simpa [pathRows, totalPortReads] using hstepP
  -- (3) Loop Q-DAG (`loopSharedRows`) → BOTH `ProofWitness` and MMB stream
  obtain ⟨mLoop, uLoop, hLoopRun, hLoopRead, hLoopErase, _⟩ :=
    GSLTProofs.Controls.corpus_loop_shared_reuse_positive
  let dLoop := GSLTProofs.readBackEmptyRows corpus hLoopRun hLoopRead
  let wLoop := compileDerivation corpus dLoop
  have hLoopOk : (Systems.MM0.checker (gsltScope corpus)).check (encodePattern loopClaim) wLoop = true :=
    compileDerivation_accepted corpus dLoop
  have hLoopRB : (readBackGSLTMM0 corpus loopClaim wLoop hLoopOk).erase =
      .node GSLTProofs.Controls.stepAAAInst
        [.node GSLTProofs.Controls.edgeAAInst [], .node GSLTProofs.Controls.edgeAAInst []] := by
    rw [readBackGSLTMM0_compileDerivation]; exact hLoopErase
  obtain ⟨nodesL, rootL, streamL, hvL, hlenL, _, hEqL, hchkL, hrunL, _, hstepL, _⟩ :=
    compileDag_stream_accepted_and_linear corpus GSLTProofs.Controls.loopSharedRows hLoopRun hLoopRead
  have hlenL2 : nodesL.length = 2 := by simpa [GSLTProofs.Controls.loopSharedRows] using hlenL
  have hstepL4 : proofStepCount streamL ≤ 4 := by
    simpa [GSLTProofs.Controls.loopSharedRows, totalPortReads] using hstepL
  exact ⟨⟨wPath, hPathOk, hPathRB, ⟨_, rfl⟩⟩,
    ⟨nodesP, rootP, streamP, hvP, hlenP3, hEqP, hstepP5, hchkP, hrunP⟩,
    ⟨wLoop, hLoopOk, hLoopRB⟩,
    ⟨nodesL, rootL, streamL, hvL, hlenL2, hEqL, hstepL4, hchkL, hrunL⟩⟩

/-! ### Positive Control 2: Concrete `expCorpus` `k = 4` linear MMB stream (`51` cmds / `5` DAG nodes)
vs unconditional exponential `ProofWitness` lower bound (`≥ 31 ≥ 16`) -/

theorem exp_k4_mmb_vs_proofWitness_positive :
    (expMMBStream 4).length = 51 ∧
    (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry 4) (expMMBStream 4) = true ∧
    (Systems.MM0Proofs.running expMMBTables (fun _ => true)).check (expMMBEntry 4) (expMMBStream 4) = true ∧
    (∃ (nodes : List GSLTDagNode) (rootId : Nat) (stream : List ProofCmd),
      ValidGSLTDag expCorpus nodes ∧ nodes.length = 5 ∧
      stream = compileDagNodeToMMB nodes rootId ∧ proofStepCount stream ≤ 13 ∧
      (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry (expClaim 4)) stream = true ∧
      (Systems.MM0Proofs.running (gsltDagTables nodes) (fun _ => true)).check (dagRootEntry (expClaim 4)) stream = true) ∧
    (∀ w : ProofWitness,
      (Systems.MM0.checker (gsltScope expCorpus)).check (encodePattern (expClaim 4)) w = true →
      31 ≤ Cost.proofSize w ∧ 16 ≤ Cost.proofSize w) ∧
    (∀ w : ProofWitness,
      (Systems.MM0.checker expMMBKernelScope).check (expMMBClaimPreterm 4) w = true →
      31 ≤ Cost.proofSize w ∧ 16 ≤ Cost.proofSize w) := by
  obtain ⟨hlen, hchk, hrun, hgslt, hkern⟩ := exp_mmb_linear_vs_proofWitness_exponential 4
  have hrunQ := GSLTProofs.run_expRows 4
  have hreadQ := GSLTProofs.read_expRows_final 4
  obtain ⟨nodes, rootId, stream, hv, hnodesLen, _, hEqD, hchkD, hrunD, _, hstepD, _⟩ :=
    compileDag_stream_accepted_and_linear expCorpus (GSLTProofs.expRows 4) hrunQ hreadQ
  have h5 : nodes.length = 5 := by rw [hnodesLen, GSLTProofs.expRows_length]
  have h13 : proofStepCount stream ≤ 13 := by
    rw [GSLTProofs.expRows_length, GSLTProofs.expRows_portReads] at hstepD
    omega
  exact ⟨hlen, hchk, hrun, ⟨nodes, rootId, stream, hv, h5, hEqD, h13, hchkD, hrunD⟩, hgslt, hkern⟩

/-! ### Positive Control 3: Higher-order binder-scoped `ScopedEq` export (`congr` under binder +
`.alpha` via real `ConvWitness.unfold` + `.trans`) verified by `ProofWitness.Checks`, `MM0.readBack`,
`readBackEq` round-trip, and explicit non-unit `Cost.proofSize` -/

def demoScopedEqDerivation :
    ScopedEqDerivation T [] ⟨[], GSLTProofs.Controls.eqJoint42To108⟩ :=
  .trans
    (.congr [] joint.op
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
      (.cons (.refl [] bodyVar) (.cons (.refl [] bodyVac) .nil)))
    (.alpha [] joint.op
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
      (.cons bodyVar (.cons bodyVac .nil)))

theorem scoped_eq_binder_alpha_mm0_positive :
    let j : HypScopedEq T := ⟨[], GSLTProofs.Controls.eqJoint42To108⟩
    let w : ProofWitness := compileEq qdControlsCodec demoScopedEqDerivation
    ∃ (ok : (Systems.MM0.checker (eqScope qdControlsCodec T [])).check
        (encodeHypScopedEq qdControlsCodec j) w = true),
      readBackEq qdControlsCodec j w ok = demoScopedEqDerivation ∧
      (∃ d : JudgmentDerivation.Derivation (Systems.MM0.signature (eqScope qdControlsCodec T []))
          (encodeHypScopedEq qdControlsCodec j),
        (Systems.MM0.readBack (eqScope qdControlsCodec T [])).read
          (encodeHypScopedEq qdControlsCodec j) w ok = d) ∧
      Cost.proofSize w = eqDerivationWitnessCost qdControlsCodec demoScopedEqDerivation ∧
      5 < Cost.proofSize w := by
  intro j w
  have hok : (Systems.MM0.checker (eqScope qdControlsCodec T [])).check
      (encodeHypScopedEq qdControlsCodec j) w = true :=
    compileEq_accepted qdControlsCodec demoScopedEqDerivation
  have hrb : readBackEq qdControlsCodec j w hok = demoScopedEqDerivation :=
    readBackEq_compileEq qdControlsCodec demoScopedEqDerivation _
  have hsz : Cost.proofSize w = eqDerivationWitnessCost qdControlsCodec demoScopedEqDerivation :=
    compileEq_proofSize qdControlsCodec demoScopedEqDerivation
  have hgt : 5 < Cost.proofSize w := by
    rw [hsz]
    simp only [demoScopedEqDerivation, eqDerivationWitnessCost, eqArgsDerivationWitnessCost]
    have ha := alphaStepWitnessCost_gt_one qdControlsCodec [] joint.op
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 42 .nil))
      (QDagPresentation.Controls.mkNames QDagPresentation.Controls.T_joint (.cons 108 .nil))
      (.cons bodyVar (.cons bodyVac .nil))
    omega
  exact ⟨hok, hrb, ⟨_, rfl⟩, hsz, hgt⟩

/-! ### Negative Control 1: Unprovable GSLT patterns (`aData` in `corpus`, every pattern in
`emptyRuleCorpus`) have NO accepted MM0 `ProofWitness` and NO accepted MMB stream -/

theorem unprovable_gslt_refused_in_mm0_negative :
    (∀ w : ProofWitness,
      (Systems.MM0.checker (gsltScope corpus)).check (encodePattern aData) w = false) ∧
    (∀ (nodes : List GSLTDagNode), ValidGSLTDag corpus nodes →
      ∀ stream : List ProofCmd,
        (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry aData) stream = false) ∧
    (∀ (pat : Pattern) (w : ProofWitness),
      (Systems.MM0.checker (gsltScope emptyRuleCorpus)).check (encodePattern pat) w = false) ∧
    (∀ (nodes : List GSLTDagNode), ValidGSLTDag emptyRuleCorpus nodes →
      ∀ (pat : Pattern) (stream : List ProofCmd),
        (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry pat) stream = false) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w
    cases h : (Systems.MM0.checker (gsltScope corpus)).check (encodePattern aData) w
    · rfl
    · exact False.elim (GSLTCalculus.Controls.datum_unprovable
        ((mm0_provable_iff_gslt_provable corpus aData).mp
          ((Systems.MM0.checker_authority (gsltScope corpus)).sound _ _ h)))
  · intro nodes hv stream
    cases h : (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry aData) stream
    · rfl
    · exact False.elim (GSLTCalculus.Controls.datum_unprovable (dag_stream_sound hv h))
  · intro pat w
    cases h : (Systems.MM0.checker (gsltScope emptyRuleCorpus)).check (encodePattern pat) w
    · rfl
    · exact False.elim (GSLTCalculus.Controls.empty_unprovable pat
        ((mm0_provable_iff_gslt_provable emptyRuleCorpus pat).mp
          ((Systems.MM0.checker_authority (gsltScope emptyRuleCorpus)).sound _ _ h)))
  · intro nodes hv pat stream
    cases h : (Systems.MM0.streamChecker (gsltDagTables nodes)).check (dagRootEntry pat) stream
    · rfl
    · exact False.elim (GSLTCalculus.Controls.empty_unprovable pat (dag_stream_sound hv h))

/-! ### Negative Control 2: Tampered MM0 witnesses (wrong conclusion, swapped children, missing
premise, illegal DV/alias, unadmitted rule) are ALL refused by `MM0.checker` and `MM0.streamChecker` -/

theorem tampered_mm0_witnesses_refused_negative :
    let wEdgeAB : ProofWitness := .theoremApp (encRuleInstanceNat GSLTProofs.Controls.edgeABInst) [] []
    let wEdgeBC : ProofWitness := .theoremApp (encRuleInstanceNat GSLTProofs.Controls.edgeBCInst) [] []
    let wStepGood : ProofWitness :=
      .theoremApp (encRuleInstanceNat GSLTProofs.Controls.stepABCInst) [] [wEdgeAB, wEdgeBC]
    let wStepSwapped : ProofWitness :=
      .theoremApp (encRuleInstanceNat GSLTProofs.Controls.stepABCInst) [] [wEdgeBC, wEdgeAB]
    let wStepMissing : ProofWitness :=
      .theoremApp (encRuleInstanceNat GSLTProofs.Controls.stepABCInst) [] [wEdgeAB]
    -- (a) Wrong conclusion claim
    (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData bData)) wStepGood = false ∧
    -- (b) Swapped premise children
    (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData cData)) wStepSwapped = false ∧
    -- (c) Missing premise
    (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData cData)) wStepMissing = false ∧
    -- (d) Illegal DV / bound-variable aliasing
    (Systems.MM0.checker dvScope).check (.term 0)
        (.theoremApp 0 [.var 0, .var 1, .app (.term 2) (.var 0)] []) = false ∧
    (Systems.MM0.checker dvScope).check (.term 0)
        (.theoremApp 0 [.var 0, .var 0, .term 0] []) = false ∧
    -- (e) Citing an unadmitted rule in `MM0.checker` and `MM0.streamChecker`
    (Systems.MM0.checker (gsltScope emptyRuleCorpus)).check
        (encodePattern (judgmentPath theoryData aData cData)) wStepGood = false ∧
    (Systems.MM0.checker expMMBKernelScope).check (expMMBClaimPreterm 0)
        (.theoremApp 2 [] []) = false ∧
    (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry 0)
        [.term 0, .term 2, .term 2, .term 3, .thm 2] = false ∧
    -- (f) Tampered MMB stream claiming `expClaim 1` with the `expClaim 0` stream
    (Systems.MM0.streamChecker expMMBTables).check (expMMBEntry 1) (expMMBStream 0) = false := by
  intro wEdgeAB wEdgeBC wStepGood wStepSwapped wStepMissing
  have hWrongConcl : (Systems.MM0.checker (gsltScope corpus)).check
      (encodePattern (judgmentPath theoryData aData bData)) wStepGood = false := by
    cases h : (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData bData)) wStepGood
    · rfl
    · obtain ⟨ri, ps, hri, hi, _⟩ := gslt_theoremApp_inv h
      rw [decRuleInstanceNatCanonical_enc] at hri
      obtain rfl := Option.some.inj hri
      have hbad : instantiateRule? corpus GSLTProofs.Controls.stepABCInst =
          some ([judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData],
            judgmentPath theoryData aData cData) := by
        simp [instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
          InferenceChecker.ruleId, GSLTProofs.Controls.stepABCInst, CalculusLanguageDef.lookupRule?,
          argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
          instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, judgmentPath,
          theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
          Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
      rw [hbad] at hi
      have heq := (Prod.mk.inj (Option.some.inj hi)).2
      simp [judgmentPath, bData, cData] at heq
  have hSwapped : (Systems.MM0.checker (gsltScope corpus)).check
      (encodePattern (judgmentPath theoryData aData cData)) wStepSwapped = false := by
    cases h : (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData cData)) wStepSwapped
    · rfl
    · obtain ⟨ri, ps, hri, hi, hcl⟩ := gslt_theoremApp_inv h
      rw [decRuleInstanceNatCanonical_enc] at hri
      obtain rfl := Option.some.inj hri
      have hinstS : instantiateRule? corpus GSLTProofs.Controls.stepABCInst =
          some ([judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData],
            judgmentPath theoryData aData cData) := by
        simp [instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
          InferenceChecker.ruleId, GSLTProofs.Controls.stepABCInst, CalculusLanguageDef.lookupRule?,
          argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
          instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, judgmentPath,
          theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
          Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
      rw [hinstS] at hi
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hi)
      cases hcl with
      | cons hc1 _ =>
          have hok1 : (Systems.MM0.checker (gsltScope corpus)).check
              (encodePattern (judgmentEdge theoryData aData bData)) wEdgeBC = true :=
            Systems.MM0.checker_check_iff.mpr hc1
          obtain ⟨ri1, ps1, hri1, hi1, _⟩ := gslt_theoremApp_inv hok1
          rw [decRuleInstanceNatCanonical_enc] at hri1
          obtain rfl := Option.some.inj hri1
          have hinstBC : instantiateRule? corpus GSLTProofs.Controls.edgeBCInst =
              some ([], judgmentEdge theoryData bData cData) := by
            simp [instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
              InferenceChecker.ruleId, GSLTProofs.Controls.edgeBCInst, CalculusLanguageDef.lookupRule?,
              argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
              instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge,
              theoryData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
              Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
          rw [hinstBC] at hi1
          have hconcl := (Prod.mk.inj (Option.some.inj hi1)).2
          simp [judgmentEdge, aData, bData, cData] at hconcl
  have hMissing : (Systems.MM0.checker (gsltScope corpus)).check
      (encodePattern (judgmentPath theoryData aData cData)) wStepMissing = false := by
    cases h : (Systems.MM0.checker (gsltScope corpus)).check
        (encodePattern (judgmentPath theoryData aData cData)) wStepMissing
    · rfl
    · obtain ⟨ri, ps, hri, hi, hcl⟩ := gslt_theoremApp_inv h
      rw [decRuleInstanceNatCanonical_enc] at hri
      obtain rfl := Option.some.inj hri
      have hinstS : instantiateRule? corpus GSLTProofs.Controls.stepABCInst =
          some ([judgmentEdge theoryData aData bData, judgmentEdge theoryData bData cData],
            judgmentPath theoryData aData cData) := by
        simp [instantiateRule?, corpus, corpusDefinition, factRule, edgeRule, stepRule,
          InferenceChecker.ruleId, GSLTProofs.Controls.stepABCInst, CalculusLanguageDef.lookupRule?,
          argumentsValidAt, argumentValidAt, instantiateSchema?, instantiateSchemaAt?,
          instantiateSchemas?, instantiateSchemasAt?, lookupArgumentAt?, judgmentEdge, judgmentPath,
          theoryData, aData, bData, cData, Pattern.isGroundAt, Pattern.isGroundListAt,
          Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList]
      rw [hinstS] at hi
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj hi)
      have hlen := hcl.length_eq
      simp at hlen
  have hEmptyUnadm : (Systems.MM0.checker (gsltScope emptyRuleCorpus)).check
      (encodePattern (judgmentPath theoryData aData cData)) wStepGood = false :=
    unprovable_gslt_refused_in_mm0_negative.2.2.1 _ _
  refine ⟨hWrongConcl, hSwapped, hMissing, by decide +kernel, by decide +kernel,
    hEmptyUnadm, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Controls

end Mettapedia.Logic.TierZero.QDag.MM0Export
