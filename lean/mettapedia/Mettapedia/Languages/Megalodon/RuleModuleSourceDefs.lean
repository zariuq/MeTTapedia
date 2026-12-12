module

public import Mettapedia.Languages.Megalodon.RealizationSource
public import Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge

/-!
# Full Source-Bound Value Decoder and Head Specifications for `MegalodonKernel.module`

Reuses `RealizationSource.MegalodonKernel.module` and `RealizationSource.rows` directly (loaded
from `MegalodonKernel.module` via `#module_file`, zero hand-copied rules), certifies all 773
rewrite rules in a single fused `O(N)` kernel pass (`allModuleWellFormed_of_bool`), defines the
complete 36-sort value universe (`MgVal`), the flat O(1)-projection constructor decoder
(`mgEvalCon`, all 98 data constructors), and the complete head-indexed soundness specification
(`MgHeadSound`) covering **all 164 judgment heads** with honest mathematical statements and a
**`| _, _, _ => False`** catch-all (zero heads fall through to `True`).

Also provides exact bridge theorems specializing polymorphic `MThy` judgments on indexed theories
(`MThy.idx T`) to `TmDeltaTT`, `TmNormTT`, `TmInferEnv`, `TmIsPropEnv`, `PfRefIdx`, `ThmCheckIdx`,
`PfLazy`, `ThmCheckLazy`, `IndexedReachabilityGuard.Checks`, and `SearchFullAdmitStep`.
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace Mettapedia.Languages.Megalodon.RuleModuleSourceDefs

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule RewriteRule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ModuleReading.SourceBridge
open Mettapedia.Languages.Megalodon.RealizationSource
open Mettapedia.Languages.Megalodon.RuleModuleBindings
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.Languages.Megalodon.RuleModuleHoleSoundness
open Mettapedia.Languages.Megalodon.TheoryAdmissionSoundness
open Mettapedia.Languages.Megalodon.KernelExactAdmission
open Mettapedia.Languages.Megalodon.IndexedReachabilityGuard
open Mettapedia.Languages.Megalodon.KernelReachabilityAndPrims

/-! ## Section 1: Extracted Rules and Single-Pass Structural Certification -/

/-- All 773 rewrite rules of `MegalodonKernel.module`, reused directly from
`RealizationSource.rows` (loaded via `#module_file`). -/
abbrev mgRows : List RewriteRule := RealizationSource.rows

/-- `SourceBridge.extractSingleTheory?` extracts the exact same constructors and 773 rewrite rules
as `RealizationSource.sourceTable?`. -/
theorem mgRows_eq_extract :
    extractSingleTheory? RealizationSource.MegalodonKernel.module "MegalodonKernel" "Kernel" =
      some (RealizationSource.constructors, mgRows) := by decide +kernel

theorem mgRows_length : mgRows.length = 773 := by decide +kernel

/-- On-demand `ModuleReading` rule table indexed directly by `Fin mgRows.length`. -/
abbrev mgRule : Fin mgRows.length → FModuleRule (Fin mgRows.length) :=
  rowRule mgRows

/-- Helper converting a raw `Nat` index `< 773` into `Fin mgRows.length`. -/
def mgIdx (n : Nat) (h : n < mgRows.length := by rw [mgRows_length]; omega) : Fin mgRows.length :=
  ⟨n, h⟩

/-- Single fused kernel pass certifying all 4 structural invariants across all 773 rows. -/
theorem mg_allWellFormed :
    (∀ i : Fin mgRows.length,
      (rewriteRuleToModuleRule? (L := Fin mgRows.length) (mgRows.get i)).isSome = true) ∧
    (∀ i : Fin mgRows.length, termHead? (mgRule i).lhs ≠ none) ∧
    (∀ i : Fin mgRows.length, RangeRestricted (mgRule i)) ∧
    (∀ i : Fin mgRows.length, QueriesBound (mgRule i)) :=
  allModuleWellFormed_of_bool (by decide +kernel)

theorem mg_allAppLhs : ∀ i : Fin mgRows.length, termHead? (mgRule i).lhs ≠ none :=
  mg_allWellFormed.2.1

theorem mg_allRangeRestricted : ∀ i : Fin mgRows.length, RangeRestricted (mgRule i) :=
  mg_allWellFormed.2.2.1

theorem mg_allQueriesBound : ∀ i : Fin mgRows.length, QueriesBound (mgRule i) :=
  mg_allWellFormed.2.2.2

/-! ## Section 2: Remaining 3 Data Sorts (`Sel`, `Sels`, `MThy`) and Helper Bridges -/

/-- Selection entry in the unindexed selection list (`Sel`, `MegalodonKernel.module`). -/
inductive Sel
  | param (n : Name) (a : Tp)
  | known (n : Name) (p : Tm)
  deriving DecidableEq, Repr

/-- Unindexed selection list (`Sels`, `MegalodonKernel.module`). -/
inductive Sels
  | nil
  | cons (s : Sel) (rest : Sels)
  deriving DecidableEq, Repr

/-- Unified `Thy` sort covering both the list-backed theory `"thy"` and the radix-trie indexed
theory `"thy.idx"` (`FullIdxThy`). -/
inductive MThy
  | list (ps : Prims) (rs : Names) (ds : Decls) (ss : Sels)
  | idx (T : FullIdxThy)
  deriving DecidableEq, Repr

/-! ### 2.1 Public bridges for `ofBool`, `NameEq`, and `IndexedReachabilityGuard` -/

theorem ofBool_eq_t_iff {b : Bool} : ofBool b = .t ↔ b = true := by
  cases b <;> simp [ofBool]

theorem t_eq_ofBool_iff {b : Bool} : .t = ofBool b ↔ b = true := by
  cases b <;> simp [ofBool]

theorem ofBool_eq_f_iff {b : Bool} : ofBool b = .f ↔ b = false := by
  cases b <;> simp [ofBool]

theorem f_eq_ofBool_iff {b : Bool} : .f = ofBool b ↔ b = false := by
  cases b <;> simp [ofBool]

theorem boolNot_ofBool_iff {a : Bool} {r : MBool} :
    BoolNot (ofBool a) r ↔ r = ofBool (!a) := by
  cases a <;> constructor <;> intro h
  · cases h; rfl
  · subst h; exact .f
  · cases h; rfl
  · subst h; exact .t

theorem nameEq_t_iff {a b : Name} : NameEq a b .t ↔ a = b := by
  rw [nameEq_iff]
  by_cases h : a = b <;> simp [h]

theorem nameEq_f_iff {a b : Name} : NameEq a b .f ↔ a ≠ b := by
  rw [nameEq_iff]
  by_cases h : a = b <;> simp [h]

theorem nameEq_ofBool_iff {a b : Name} {r : MBool} :
    NameEq a b r ↔ r = ofBool (a == b) := by
  rw [nameEq_iff]
  by_cases h : a = b
  · subst h; simp [ofBool]
  · simp [h, beq_eq_false_iff_ne.mpr h, ofBool]

theorem namesHasFn_cons_ne {m n : Name} {rest : Names} (h : n ≠ m) :
    namesHasFn (.cons m rest) n = namesHasFn rest n := by
  simp [namesHasFn, beq_eq_false_iff_ne.mpr h]

theorem dsTerm_complete (ds : Decls) (n : Name) : DsTerm ds n (dsTermFn ds n) := by
  induction ds with
  | nil => exact .nil
  | cons d rest ih =>
    cases d with
    | param m a =>
      by_cases h : n = m
      · simp [dsTermFn, h]; exact .paramHit (nameEq_t_iff.mpr rfl)
      · simp [dsTermFn, h]; exact .paramNext (nameEq_f_iff.mpr h) ih
    | defn m a b =>
      by_cases h : n = m
      · simp [dsTermFn, h]; exact .defHit (nameEq_t_iff.mpr rfl)
      · simp [dsTermFn, h]; exact .defNext (nameEq_f_iff.mpr h) ih
    | real m a b =>
      by_cases h : n = m
      · simp [dsTermFn, h]; exact .realHit (nameEq_t_iff.mpr rfl)
      · simp [dsTermFn, h]; exact .realNext (nameEq_f_iff.mpr h) ih
    | axiom_ m p => exact .skipAxiom ih
    | hole m p => exact .skipHole ih
    | thm m p => exact .skipThm ih

theorem dsTerm_iff {ds : Decls} {n : Name} {e : TermEntry} :
    DsTerm ds n e ↔ e = dsTermFn ds n :=
  ⟨fun h => (dsTerm_sound h).symm, fun h => h ▸ dsTerm_complete ds n⟩

theorem mgHas_eq {s : NameSet} {n : Name} {v : MBool}
    (h : IndexedReachabilityGuard.Has s n v) : v = ofBool (nsHasFn s n) := by
  induction h with
  | nil => rfl
  | @here b _ _ => cases b <;> rfl
  | left _ ih | right _ ih => simpa only [nsHasFn] using ih

theorem mgHas_false {s : NameSet} {n : Name}
    (h : IndexedReachabilityGuard.Has s n .f) : nsHasFn s n = false := by
  have hv := mgHas_eq h
  exact f_eq_ofBool_iff.mp hv

theorem mgSingle_eq {n : Name} {s : NameSet}
    (h : IndexedReachabilityGuard.Single n s) : s = nsSingleFn n := by
  induction h with
  | nil => rfl
  | left _ ih | right _ ih => simp [nsSingleFn, ih]

private theorem nsUnionFn_idem (s : NameSet) : nsUnionFn s s = s := by
  induction s with
  | nil => rfl
  | node v l r hl hr => cases v <;> simp [nsUnionFn, hl, hr]

theorem mgUnion_eq {a b s : NameSet}
    (h : IndexedReachabilityGuard.Union a b s) : s = nsUnionFn a b := by
  induction h with
  | @same a b eq =>
    by_cases hab : a = b
    · subst hab; exact (nsUnionFn_idem a).symm
    · simpa [hab] using nsEq_iff.mp eq
  | leftNil _ => rfl
  | rightNil _ => rfl
  | @node v l r w _ _ u _ _ _ bits _ _ hl hr =>
    cases v <;> cases w <;> cases bits <;> simp [nsUnionFn, hl, hr]

theorem mgUnion_complete (a b : NameSet) :
    IndexedReachabilityGuard.Union a b (nsUnionFn a b) := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .same .nn
    | node _ _ _ => exact .leftNil .nc
  | node v l r hl hr =>
    cases b with
    | nil => exact .rightNil .cn
    | node w l' r' =>
      by_cases eq : NameSet.node v l r = .node w l' r'
      · rw [← eq, nsUnionFn_idem]
        exact .same (nsEq_iff.mpr (by simp))
      · apply IndexedReachabilityGuard.Union.node (nsEq_iff.mpr (by simp [eq])) _ (hl l') (hr r')
        cases v <;> cases w <;> first | exact .t | exact .f

theorem mgUnion_iff {a b s : NameSet} :
    IndexedReachabilityGuard.Union a b s ↔ s = nsUnionFn a b :=
  ⟨mgUnion_eq, fun h => h ▸ mgUnion_complete a b⟩

/-! ### 2.2 Auxiliary Total Functions & Exact Inductives -/

/-- Exact unary length of a `TpList` (`tps.len`). -/
def tpsLenUNat : TpList → UNat
  | .nil => .z
  | .cons _ rest => .s (tpsLenUNat rest)

theorem tpsLenUNat_toNat (ts : TpList) : (tpsLenUNat ts).toNat = tpsLenFn ts := by
  induction ts with
  | nil => rfl
  | cons _ rest ih => simp [tpsLenUNat, tpsLenFn, ih]

/-- Exact inductive transcription of `tm.closed` (`MegalodonKernel.module` lines 551–562). -/
inductive TmClosed : UNat → Tm → MBool → Prop
  | dbLt {k i : UNat} : NatCmp i k .lt → TmClosed k (.db i) .t
  | dbEq {k i : UNat} : NatCmp i k .eq → TmClosed k (.db i) .f
  | dbGt {k i : UNat} : NatCmp i k .gt → TmClosed k (.db i) .f
  | named {k : UNat} {n : Name} : TmClosed k (.named n) .t
  | prim {k i : UNat} : TmClosed k (.prim i) .t
  | app {k : UNat} {f x : Tm} {a b r : MBool} :
      TmClosed k f a → TmClosed k x b → BoolAnd a b r → TmClosed k (.app f x) r
  | lam {k : UNat} {a : Tp} {b : Tm} {r : MBool} :
      TmClosed (.s k) b r → TmClosed k (.lam a b) r
  | imp {k : UNat} {p q : Tm} {a b r : MBool} :
      TmClosed k p a → TmClosed k q b → BoolAnd a b r → TmClosed k (.imp p q) r
  | all {k : UNat} {a : Tp} {b : Tm} {r : MBool} :
      TmClosed (.s k) b r → TmClosed k (.all a b) r
  | typeApp {k : UNat} {f : Tm} {a : Tp} {r : MBool} :
      TmClosed k f r → TmClosed k (.typeApp f a) r
  | typeLam {k : UNat} {b : Tm} {r : MBool} :
      TmClosed k b r → TmClosed k (.typeLam b) r
  | typeAll {k : UNat} {b : Tm} {r : MBool} :
      TmClosed k b r → TmClosed k (.typeAll b) r

private theorem natCmp_lt_toNat {i k : UNat} (h : NatCmp i k .lt) : i.toNat < k.toNat := by
  have h1 := natCmp_iff.mp h
  cases hord : compare i.toNat k.toNat with
  | lt => exact Nat.compare_eq_lt.mp hord
  | eq => simp [hord, cmpOfOrdering] at h1
  | gt => simp [hord, cmpOfOrdering] at h1

private theorem natCmp_eq_toNat {i k : UNat} (h : NatCmp i k .eq) : i.toNat = k.toNat := by
  have h1 := natCmp_iff.mp h
  cases hord : compare i.toNat k.toNat with
  | lt => simp [hord, cmpOfOrdering] at h1
  | eq => exact Nat.compare_eq_eq.mp hord
  | gt => simp [hord, cmpOfOrdering] at h1

private theorem natCmp_gt_toNat {i k : UNat} (h : NatCmp i k .gt) : k.toNat < i.toNat := by
  have h1 := natCmp_iff.mp h
  cases hord : compare i.toNat k.toNat with
  | lt => simp [hord, cmpOfOrdering] at h1
  | eq => simp [hord, cmpOfOrdering] at h1
  | gt => exact Nat.compare_eq_gt.mp hord

theorem tmClosed_sound {k : UNat} {m : Tm} {r : MBool} (h : TmClosed k m r) :
    r = ofBool (decide (tmFv m ≤ k.toNat)) := by
  induction h with
  | dbLt hcmp =>
    have hlt := natCmp_lt_toNat hcmp
    simp [tmFv, ofBool, Nat.succ_le_of_lt hlt]
  | dbEq hcmp =>
    have heq := natCmp_eq_toNat hcmp
    simp [tmFv, ofBool, heq]
  | @dbGt k i hcmp =>
    have hgt := natCmp_gt_toNat hcmp
    have hnot : ¬ (i.toNat + 1 ≤ k.toNat) := by omega
    simp [tmFv, ofBool, hnot]
  | named | prim => simp [tmFv, ofBool]
  | app _ _ hand iha ihb =>
    subst iha ihb
    rw [boolAnd_ofBool_iff.mp hand]
    congr 1
    simp [tmFv, Nat.max_le]
  | lam _ ih =>
    rw [ih]; congr 1
    simp only [tmFv, UNat.toNat_s]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  | imp _ _ hand iha ihb =>
    subst iha ihb
    rw [boolAnd_ofBool_iff.mp hand]
    congr 1
    simp [tmFv, Nat.max_le]
  | all _ ih =>
    rw [ih]; congr 1
    simp only [tmFv, UNat.toNat_s]
    exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
  | typeApp _ ih | typeLam _ ih | typeAll _ ih =>
    exact ih

theorem tmClosed_complete (k : UNat) (m : Tm) :
    TmClosed k m (ofBool (decide (tmFv m ≤ k.toNat))) := by
  induction m generalizing k with
  | db i =>
    cases hord : compare i.toNat k.toNat with
    | lt =>
      have hlt := Nat.compare_eq_lt.mp hord
      have hcmp : NatCmp i k .lt := natCmp_iff.mpr (by simp [hord, cmpOfOrdering])
      have : ofBool (decide (tmFv (.db i) ≤ k.toNat)) = .t := by
        simp [tmFv, ofBool, Nat.succ_le_of_lt hlt]
      rw [this]; exact .dbLt hcmp
    | eq =>
      have heq := Nat.compare_eq_eq.mp hord
      have hcmp : NatCmp i k .eq := natCmp_iff.mpr (by simp [hord, cmpOfOrdering])
      have : ofBool (decide (tmFv (.db i) ≤ k.toNat)) = .f := by simp [tmFv, ofBool, heq]
      rw [this]; exact .dbEq hcmp
    | gt =>
      have hgt := Nat.compare_eq_gt.mp hord
      have hcmp : NatCmp i k .gt := natCmp_iff.mpr (by simp [hord, cmpOfOrdering])
      have hnot : ¬ (i.toNat + 1 ≤ k.toNat) := by omega
      have : ofBool (decide (tmFv (.db i) ≤ k.toNat)) = .f := by simp [tmFv, ofBool, hnot]
      rw [this]; exact .dbGt hcmp
  | named _ => exact .named
  | prim _ => exact .prim
  | app f x ihf ihx =>
    have heq : decide (tmFv (.app f x) ≤ k.toNat) =
        (decide (tmFv f ≤ k.toNat) && decide (tmFv x ≤ k.toNat)) := by
      simp [tmFv, Nat.max_le]
    rw [heq]
    exact .app (ihf k) (ihx k) (boolAnd_ofBool_iff.mpr rfl)
  | lam a b ih =>
    have heq : decide (tmFv (.lam a b) ≤ k.toNat) = decide (tmFv b ≤ (UNat.s k).toNat) := by
      simp only [tmFv, UNat.toNat_s]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [heq]; exact .lam (ih (.s k))
  | imp p q ihp ihq =>
    have heq : decide (tmFv (.imp p q) ≤ k.toNat) =
        (decide (tmFv p ≤ k.toNat) && decide (tmFv q ≤ k.toNat)) := by
      simp [tmFv, Nat.max_le]
    rw [heq]
    exact .imp (ihp k) (ihq k) (boolAnd_ofBool_iff.mpr rfl)
  | all a b ih =>
    have heq : decide (tmFv (.all a b) ≤ k.toNat) = decide (tmFv b ≤ (UNat.s k).toNat) := by
      simp only [tmFv, UNat.toNat_s]
      exact decide_eq_decide.mpr ⟨fun h => by omega, fun h => by omega⟩
    rw [heq]; exact .all (ih (.s k))
  | typeApp f _ ih => exact .typeApp (ih k)
  | typeLam b ih => exact .typeLam (ih k)
  | typeAll b ih => exact .typeAll (ih k)

theorem tmClosed_iff {k : UNat} {m : Tm} {r : MBool} :
    TmClosed k m r ↔ r = ofBool (decide (tmFv m ≤ k.toNat)) :=
  ⟨tmClosed_sound, fun h => h ▸ tmClosed_complete k m⟩

theorem tmClosed_z_iff {m : Tm} {r : MBool} :
    TmClosed .z m r ↔ r = ofBool (tmFv m == 0) := by
  rw [tmClosed_iff]
  have h : decide (tmFv m ≤ UNat.z.toNat) = (tmFv m == 0) := by
    cases tmFv m <;> rfl
  rw [h]

/-- Functional mirror of `tms.closed`. -/
def tmsClosedFn (k : UNat) : TmList → Bool
  | .nil => true
  | .cons m rest => decide (tmFv m ≤ k.toNat) && tmsClosedFn k rest

/-- Functional mirror of `tms.prot`. -/
def tmsProtFn : TmList → Bool
  | .nil => true
  | .cons m rest => tmProt m && tmsProtFn rest

/-- Functional mirror of `ctx.safe`. -/
def ctxSafeFn : Ctx → Bool
  | .ctx _ ts hs => tmsClosedFn (tpsLenUNat ts) hs && tmsProtFn hs

/-- Functional mirror of `te.has`. -/
def teHasFn : TermEntry → Bool
  | .absent => false
  | .param _ => true
  | .defn _ _ => true

/-- Functional mirror of `ke.has`. -/
def keHasFn : KnownEntry → Bool
  | .absent => false
  | .known _ => true

/-- Functional mirror of `ds.known`. -/
def dsKnownFn : Decls → Name → KnownEntry
  | .nil, _ => .absent
  | .cons (.axiom_ m p) rest, n => if n = m then .known p else dsKnownFn rest n
  | .cons (.hole m p) rest, n => if n = m then .known p else dsKnownFn rest n
  | .cons (.thm m p) rest, n => if n = m then .known p else dsKnownFn rest n
  | .cons (.param _ _) rest, n => dsKnownFn rest n
  | .cons (.defn _ _ _) rest, n => dsKnownFn rest n
  | .cons (.real _ _ _) rest, n => dsKnownFn rest n

/-- Functional mirror of `ds.has-term`. -/
def dsHasTermFn : Decls → Name → Bool
  | .nil, _ => false
  | .cons (.param m _) rest, n => (n == m) || dsHasTermFn rest n
  | .cons (.defn m _ _) rest, n => (n == m) || dsHasTermFn rest n
  | .cons (.real m _ _) rest, n => (n == m) || dsHasTermFn rest n
  | .cons (.axiom_ _ _) rest, n => dsHasTermFn rest n
  | .cons (.hole _ _) rest, n => dsHasTermFn rest n
  | .cons (.thm _ _) rest, n => dsHasTermFn rest n

/-- Functional mirror of `ds.has-known`. -/
def dsHasKnownFn : Decls → Name → Bool
  | .nil, _ => false
  | .cons (.axiom_ m _) rest, n => (n == m) || dsHasKnownFn rest n
  | .cons (.hole m _) rest, n => (n == m) || dsHasKnownFn rest n
  | .cons (.thm m _) rest, n => (n == m) || dsHasKnownFn rest n
  | .cons (.param _ _) rest, n => dsHasKnownFn rest n
  | .cons (.defn _ _ _) rest, n => dsHasKnownFn rest n
  | .cons (.real _ _ _) rest, n => dsHasKnownFn rest n

/-- Functional mirror of `ss.param`. -/
def ssParamFn : Sels → Name → SelEntry
  | .nil, _ => .absent
  | .cons (.param m a) rest, n => if n = m then .param a else ssParamFn rest n
  | .cons (.known _ _) rest, n => ssParamFn rest n

/-- Functional mirror of `ss.known`. -/
def ssKnownFn : Sels → Name → SelEntry
  | .nil, _ => .absent
  | .cons (.known m p) rest, n => if n = m then .known p else ssKnownFn rest n
  | .cons (.param _ _) rest, n => ssKnownFn rest n

/-- Unified `thy.prim` lookup across both list-backed and indexed theories. -/
def thyPrimFn : MThy → UNat → PrimEntry
  | .list ps _ _ _, i => primsNthFn ps i.toNat
  | .idx T, i => primsNthFn T.te.ps i.toNat

/-- Unified `thy.term` lookup across both list-backed and indexed theories. -/
def thyTermFn : MThy → Name → TermEntry
  | .list _ _ ds _, n => dsTermFn ds n
  | .idx T, n => ttGetFn T.te.tt n

/-- Unified `thy.known` lookup across both list-backed and indexed theories. -/
def thyKnownFn : MThy → Name → KnownEntry
  | .list _ _ ds _, n => dsKnownFn ds n
  | .idx T, n => ktGetEntryFn T.kt n

/-- Unified `thy.fresh-term` check across both list-backed and indexed theories. -/
def thyFreshTermFn : MThy → Name → Bool
  | .list _ rs ds _, n => !(namesHasFn rs n || dsHasTermFn ds n)
  | .idx T, n => !(namesHasFn T.rs n || teHasFn (ttGetFn T.te.tt n))

/-- Unified `thy.fresh-known` check across both list-backed and indexed theories. -/
def thyFreshKnownFn : MThy → Name → Bool
  | .list _ rs ds _, n => !(namesHasFn rs n || dsHasKnownFn ds n)
  | .idx T, n => !(namesHasFn T.rs n || keHasFn (ktGetEntryFn T.kt n))

theorem thyFreshTermFn_idx_true_iff {T : FullIdxThy} {n : Name} :
    thyFreshTermFn (.idx T) n = true ↔ FullFreshTerm T n := by
  simp only [thyFreshTermFn, FullFreshTerm, Bool.not_eq_true', Bool.or_eq_false_iff]
  cases h : ttGetFn T.te.tt n <;> simp [teHasFn]

theorem thyFreshTermFn_idx_false_iff {T : FullIdxThy} {n : Name} :
    thyFreshTermFn (.idx T) n = false ↔ ¬ FullFreshTerm T n := by
  rw [← thyFreshTermFn_idx_true_iff]
  cases thyFreshTermFn (.idx T) n <;> simp

theorem thyFreshKnownFn_idx_true_iff {T : FullIdxThy} {n : Name} :
    thyFreshKnownFn (.idx T) n = true ↔ FullFreshKnown T n := by
  simp only [thyFreshKnownFn, FullFreshKnown, Bool.not_eq_true', Bool.or_eq_false_iff]
  cases h : ktGetEntryFn T.kt n <;> simp [keHasFn]

/-! ### 2.3 Polymorphic `MThy` Judgments and `.idx` Specializations -/

mutual
  /-- Polymorphic `tm.delta` over any `MThy` (`MegalodonKernel.module` lines 716–728). -/
  inductive TmDeltaThy : MThy → Tm → Tm → Prop
    | db {t : MThy} {i : UNat} : TmDeltaThy t (.db i) (.db i)
    | named {t : MThy} {n : Name} {e : TermEntry} {r : Tm} :
        thyTermFn t n = e → DeltaNamedThy t n e r → TmDeltaThy t (.named n) r
    | prim {t : MThy} {i : UNat} : TmDeltaThy t (.prim i) (.prim i)
    | app {t : MThy} {f x f2 x2 : Tm} :
        TmDeltaThy t f f2 → TmDeltaThy t x x2 → TmDeltaThy t (.app f x) (.app f2 x2)
    | lam {t : MThy} {a : Tp} {b b2 : Tm} :
        TmDeltaThy t b b2 → TmDeltaThy t (.lam a b) (.lam a b2)
    | imp {t : MThy} {p q p2 q2 : Tm} :
        TmDeltaThy t p p2 → TmDeltaThy t q q2 → TmDeltaThy t (.imp p q) (.imp p2 q2)
    | all {t : MThy} {a : Tp} {b b2 : Tm} :
        TmDeltaThy t b b2 → TmDeltaThy t (.all a b) (.all a b2)
    | typeApp {t : MThy} {f f2 : Tm} {a : Tp} :
        TmDeltaThy t f f2 → TmDeltaThy t (.typeApp f a) (.typeApp f2 a)
    | typeLam {t : MThy} {b b2 : Tm} :
        TmDeltaThy t b b2 → TmDeltaThy t (.typeLam b) (.typeLam b2)
    | typeAll {t : MThy} {b b2 : Tm} :
        TmDeltaThy t b b2 → TmDeltaThy t (.typeAll b) (.typeAll b2)

  /-- Polymorphic `delta.named` over any `MThy`. -/
  inductive DeltaNamedThy : MThy → Name → TermEntry → Tm → Prop
    | unfold {t : MThy} {n : Name} {a : Tp} {b r : Tm} :
        TmDeltaThy t b r → DeltaNamedThy t n (.defn a b) r
    | param {t : MThy} {n : Name} {a : Tp} :
        DeltaNamedThy t n (.param a) (.named n)
    | absent {t : MThy} {n : Name} :
        DeltaNamedThy t n .absent (.named n)
end

mutual
  theorem tmDeltaThy_idx_to_tt {T : FullIdxThy} : ∀ {m r : Tm},
      TmDeltaThy (.idx T) m r → TmDeltaTT T.te.tt m r
    | _, _, .db => .db
    | _, _, .named he hd => .named (ttGet_iff.mpr he.symm) (deltaNamedThy_idx_to_tt hd)
    | _, _, .prim => .prim
    | _, _, .app hf hx => .app (tmDeltaThy_idx_to_tt hf) (tmDeltaThy_idx_to_tt hx)
    | _, _, .lam hb => .lam (tmDeltaThy_idx_to_tt hb)
    | _, _, .imp hp hq => .imp (tmDeltaThy_idx_to_tt hp) (tmDeltaThy_idx_to_tt hq)
    | _, _, .all hb => .all (tmDeltaThy_idx_to_tt hb)
    | _, _, .typeApp hf => .typeApp (tmDeltaThy_idx_to_tt hf)
    | _, _, .typeLam hb => .typeLam (tmDeltaThy_idx_to_tt hb)
    | _, _, .typeAll hb => .typeAll (tmDeltaThy_idx_to_tt hb)

  theorem deltaNamedThy_idx_to_tt {T : FullIdxThy} : ∀ {n : Name} {e : TermEntry} {r : Tm},
      DeltaNamedThy (.idx T) n e r → DeltaTTNamed T.te.tt n e r
    | _, _, _, .unfold hb => .unfold (tmDeltaThy_idx_to_tt hb)
    | _, _, _, .param => .param
    | _, _, _, .absent => .absent
end

/-- Polymorphic `tm.norm` over any `MThy`. -/
inductive TmNormThy : MThy → Tm → Tm → Prop
  | mk {t : MThy} {m d r : Tm} : TmDeltaThy t m d → TmNf d r → TmNormThy t m r

theorem tmNormThy_idx_to_tt {T : FullIdxThy} {m r : Tm} (h : TmNormThy (.idx T) m r) :
    TmNormTT T.te.tt m r := by
  cases h with
  | mk hd hnf => exact .mk (tmDeltaThy_idx_to_tt hd) hnf

/-- Polymorphic `tm.infer` over any `MThy` (`MegalodonKernel.module` lines 734–744). -/
inductive TmInferThy : MThy → UNat → TpList → Tm → Tp → Prop
  | db {t : MThy} {d i : UNat} {ts : TpList} {a : Tp} :
      TpsNth ts i a → TmInferThy t d ts (.db i) a
  | prim {t : MThy} {d i : UNat} {ts : TpList} {a : Tp} :
      thyPrimFn t i = .some a → TmInferThy t d ts (.prim i) a
  | named {t : MThy} {d : UNat} {ts : TpList} {n : Name} {e : TermEntry} {a : Tp} :
      thyTermFn t n = e → InferNamed e a → TmInferThy t d ts (.named n) a
  | app {t : MThy} {d : UNat} {ts : TpList} {f x : Tm} {a b : Tp} :
      TmInferThy t d ts f (.arr a b) → TmInferThy t d ts x a →
      TmInferThy t d ts (.app f x) b
  | typeApp {t : MThy} {d : UNat} {ts : TpList} {f : Tm} {a b r : Tp} :
      TpPlain d a .t → TmInferThy t d ts f (.all b) → TpInst .z a b r →
      TmInferThy t d ts (.typeApp f a) r
  | lam {t : MThy} {d : UNat} {ts : TpList} {a b : Tp} {m : Tm} :
      TpPlain d a .t → TmInferThy t d (.cons a ts) m b →
      TmInferThy t d ts (.lam a m) (.arr a b)
  | typeLam {t : MThy} {d : UNat} {ts ts2 : TpList} {m : Tm} {b : Tp} :
      TpsShift1 ts ts2 → TmInferThy t (.s d) ts2 m b →
      TmInferThy t d ts (.typeLam m) (.all b)
  | imp {t : MThy} {d : UNat} {ts : TpList} {p q : Tm} :
      TmInferThy t d ts p .prop → TmInferThy t d ts q .prop →
      TmInferThy t d ts (.imp p q) .prop
  | all {t : MThy} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TpPlain d a .t → TmInferThy t d (.cons a ts) m .prop →
      TmInferThy t d ts (.all a m) .prop

theorem tmInferThy_idx_to_env {T : FullIdxThy} {d : UNat} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmInferThy (.idx T) d ts m a) : TmInferEnv T.te d ts m a := by
  generalize ht : MThy.idx T = t at h
  induction h with
  | db hn => exact .db hn
  | prim hp => subst ht; exact .prim (primsNth_iff.mpr hp.symm)
  | named he hn => subst ht; exact .named (ttGet_iff.mpr he.symm) hn
  | app _ _ ihf ihx => exact .app ihf ihx
  | typeApp hp _ hi ihf => exact .typeApp hp ihf hi
  | lam hp _ ihm => exact .lam hp ihm
  | typeLam hsh _ ihm => exact .typeLam hsh ihm
  | imp _ _ ihp ihq => exact .imp ihp ihq
  | all hp _ ihm => exact .all hp ihm

theorem tmInferEnv_to_thy {T : FullIdxThy} {d : UNat} {ts : TpList} {m : Tm} {a : Tp}
    (h : TmInferEnv T.te d ts m a) : TmInferThy (.idx T) d ts m a := by
  generalize hte : T.te = te at h
  induction h with
  | db hn => exact .db hn
  | prim hp =>
    have hps : T.te.ps = _ := congrArg TermEnv.ps hte
    exact .prim (by rw [thyPrimFn, hps]; exact (primsNth_iff.mp hp).symm)
  | named he hn =>
    have htt : T.te.tt = _ := congrArg TermEnv.tt hte
    exact .named (by rw [thyTermFn, htt]; exact (ttGet_iff.mp he).symm) hn
  | app _ _ ihf ihx => exact .app (ihf hte) (ihx hte)
  | typeApp hp _ hi ihf => exact .typeApp hp (ihf hte) hi
  | lam hp _ ihm => exact .lam hp (ihm hte)
  | typeLam hsh _ ihm => exact .typeLam hsh (ihm hte)
  | imp _ _ ihp ihq => exact .imp (ihp hte) (ihq hte)
  | all hp _ ihm => exact .all hp (ihm hte)

/-- Polymorphic `tm.isprop` over any `MThy` (`MegalodonKernel.module` lines 747–756). -/
inductive TmIsPropThy : MThy → UNat → TpList → Tm → Prop
  | typeAll {t : MThy} {d : UNat} {ts : TpList} {m : Tm} :
      TmIsPropThy t (.s d) .nil m → TmIsPropThy t d ts (.typeAll m)
  | db {t : MThy} {d i : UNat} {ts : TpList} :
      TmInferThy t d ts (.db i) .prop → TmIsPropThy t d ts (.db i)
  | named {t : MThy} {d : UNat} {ts : TpList} {n : Name} :
      TmInferThy t d ts (.named n) .prop → TmIsPropThy t d ts (.named n)
  | prim {t : MThy} {d i : UNat} {ts : TpList} :
      TmInferThy t d ts (.prim i) .prop → TmIsPropThy t d ts (.prim i)
  | app {t : MThy} {d : UNat} {ts : TpList} {f x : Tm} :
      TmInferThy t d ts (.app f x) .prop → TmIsPropThy t d ts (.app f x)
  | lam {t : MThy} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TmInferThy t d ts (.lam a m) .prop → TmIsPropThy t d ts (.lam a m)
  | imp {t : MThy} {d : UNat} {ts : TpList} {p q : Tm} :
      TmInferThy t d ts (.imp p q) .prop → TmIsPropThy t d ts (.imp p q)
  | all {t : MThy} {d : UNat} {ts : TpList} {a : Tp} {m : Tm} :
      TmInferThy t d ts (.all a m) .prop → TmIsPropThy t d ts (.all a m)
  | typeApp {t : MThy} {d : UNat} {ts : TpList} {f : Tm} {a : Tp} :
      TmInferThy t d ts (.typeApp f a) .prop → TmIsPropThy t d ts (.typeApp f a)
  | typeLam {t : MThy} {d : UNat} {ts : TpList} {m : Tm} :
      TmInferThy t d ts (.typeLam m) .prop → TmIsPropThy t d ts (.typeLam m)

theorem tmIsPropThy_idx_to_env {T : FullIdxThy} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropThy (.idx T) d ts m) : TmIsPropEnv T.te d ts m := by
  generalize ht : MThy.idx T = t at h
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | db hi => subst ht; exact .db (tmInferThy_idx_to_env hi)
  | named hi => subst ht; exact .named (tmInferThy_idx_to_env hi)
  | prim hi => subst ht; exact .prim (tmInferThy_idx_to_env hi)
  | app hi => subst ht; exact .app (tmInferThy_idx_to_env hi)
  | lam hi => subst ht; exact .lam (tmInferThy_idx_to_env hi)
  | imp hi => subst ht; exact .imp (tmInferThy_idx_to_env hi)
  | all hi => subst ht; exact .all (tmInferThy_idx_to_env hi)
  | typeApp hi => subst ht; exact .typeApp (tmInferThy_idx_to_env hi)
  | typeLam hi => subst ht; exact .typeLam (tmInferThy_idx_to_env hi)

theorem tmIsPropEnv_to_thy {T : FullIdxThy} {d : UNat} {ts : TpList} {m : Tm}
    (h : TmIsPropEnv T.te d ts m) : TmIsPropThy (.idx T) d ts m := by
  generalize hte : T.te = te at h
  induction h with
  | typeAll _ ih => exact .typeAll ih
  | db hi => subst hte; exact .db (tmInferEnv_to_thy hi)
  | named hi => subst hte; exact .named (tmInferEnv_to_thy hi)
  | prim hi => subst hte; exact .prim (tmInferEnv_to_thy hi)
  | app hi => subst hte; exact .app (tmInferEnv_to_thy hi)
  | lam hi => subst hte; exact .lam (tmInferEnv_to_thy hi)
  | imp hi => subst hte; exact .imp (tmInferEnv_to_thy hi)
  | all hi => subst hte; exact .all (tmInferEnv_to_thy hi)
  | typeApp hi => subst hte; exact .typeApp (tmInferEnv_to_thy hi)
  | typeLam hi => subst hte; exact .typeLam (tmInferEnv_to_thy hi)

/-- Exact transcription of `conv.typed`. -/
inductive ConvTypedThy : MThy → MBool → Tm → Tm → MBool → Prop
  | diff {t : MThy} {m n : Tm} : ConvTypedThy t .f m n .f
  | eq {t : MThy} {m n x y : Tm} {r : MBool} :
      TmNormThy t m x → TmNormThy t n y → TmEq x y r → ConvTypedThy t .t m n r

/-- Exact transcription of `tm.conv`. -/
inductive TmConvThy : MThy → UNat → TpList → Tm → Tm → MBool → Prop
  | mk {t : MThy} {d : UNat} {ts : TpList} {m n : Tm} {a b : Tp} {e r : MBool} :
      tmProt m = true → tmProt n = true →
      TmInferThy t d ts m a → TmInferThy t d ts n b →
      TpEq a b e → ConvTypedThy t e m n r →
      TmConvThy t d ts m n r

/-- Exact transcription of `tms.norm`. -/
inductive TmsNormThy : MThy → TmList → TmList → Prop
  | nil {t : MThy} : TmsNormThy t .nil .nil
  | cons {t : MThy} {m m2 : Tm} {rest rest2 : TmList} :
      TmNormThy t m m2 → TmsNormThy t rest rest2 →
      TmsNormThy t (.cons m rest) (.cons m2 rest2)

/-- Exact transcription of `tms.formed`. -/
inductive TmsFormedThy : MThy → UNat → TpList → TmList → Prop
  | nil {t : MThy} {d : UNat} {ts : TpList} : TmsFormedThy t d ts .nil
  | cons {t : MThy} {d : UNat} {ts : TpList} {m : Tm} {rest : TmList} :
      TmInferThy t d ts m .prop → TmsFormedThy t d ts rest →
      TmsFormedThy t d ts (.cons m rest)

/-- Exact transcription of `tms.formed.env`. -/
inductive TmsFormedEnv : TermEnv → UNat → TpList → TmList → Prop
  | nil {te : TermEnv} {d : UNat} {ts : TpList} : TmsFormedEnv te d ts .nil
  | cons {te : TermEnv} {d : UNat} {ts : TpList} {m : Tm} {rest : TmList} :
      TmInferEnv te d ts m .prop → TmsFormedEnv te d ts rest →
      TmsFormedEnv te d ts (.cons m rest)

/-- Polymorphic reference proof judgment `pf.ref` over any `MThy`
(`MegalodonKernel.module` lines 789–796). -/
inductive PfRefThy : MThy → Ctx → Pf → Tm → Prop
  | hyp {t : MThy} {d : UNat} {ts : TpList} {hs : TmList} {i : UNat} {h : Tm} :
      TmsNth hs i h → PfRefThy t (.ctx d ts hs) (.hyp i) h
  | known {t : MThy} {c : Ctx} {n : Name} {p q : Tm} :
      thyKnownFn t n = .known p → TmNormThy t p q → PfRefThy t c (.known n) q
  | termApp {t : MThy} {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {m : Tm}
      {a : Tp} {b m2 i r : Tm} :
      PfRefThy t (.ctx d ts hs) e (.all a b) →
      TmInferThy t d ts m a →
      TmDeltaThy t m m2 →
      TmInst .z m2 b i →
      TmNormThy t i r →
      PfRefThy t (.ctx d ts hs) (.termApp e m) r
  | proofApp {t : MThy} {c : Ctx} {e f : Pf} {p q : Tm} :
      PfRefThy t c e (.imp p q) → PfRefThy t c f p → PfRefThy t c (.proofApp e f) q
  | termLam {t : MThy} {d : UNat} {ts : TpList} {hs hs2 : TmList} {a : Tp} {e : Pf} {b : Tm} :
      TpPlain d a .t → TmsShift1 hs hs2 →
      PfRefThy t (.ctx d (.cons a ts) hs2) e b →
      PfRefThy t (.ctx d ts hs) (.termLam a e) (.all a b)
  | proofLam {t : MThy} {d : UNat} {ts : TpList} {hs : TmList} {p p2 q : Tm} {e : Pf} :
      TmInferThy t d ts p .prop → TmNormThy t p p2 →
      PfRefThy t (.ctx d ts (.cons p2 hs)) e q →
      PfRefThy t (.ctx d ts hs) (.proofLam p e) (.imp p2 q)
  | typeApp {t : MThy} {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {a : Tp} {b r : Tm} :
      TpPlain d a .t → PfRefThy t (.ctx d ts hs) e (.typeAll b) → TmTInst .z a b r →
      PfRefThy t (.ctx d ts hs) (.typeApp e a) r
  | typeLam {t : MThy} {d : UNat} {e : Pf} {q : Tm} :
      PfRefThy t (.ctx (.s d) .nil .nil) e q →
      PfRefThy t (.ctx d .nil .nil) (.typeLam e) (.typeAll q)

theorem pfRefThy_idx_to_idx {T : FullIdxThy} {c : Ctx} {e : Pf} {q : Tm}
    (h : PfRefThy (.idx T) c e q) : PfRefIdx T.te T.kt.erase c e q := by
  generalize ht : MThy.idx T = t at h
  induction h with
  | hyp hn => exact .hyp hn
  | known hk hnorm =>
    subst ht
    have hk' : KtGet T.kt.erase _ (.known _) :=
      ktGet_iff.mpr ((ktGetEntryFn_eq_erase T.kt _).symm.trans hk).symm
    exact .known hk' (tmNormThy_idx_to_tt hnorm)
  | termApp _ hinf hdel hinst hnorm ihe =>
    subst ht
    exact .termApp ihe (tmInferThy_idx_to_env hinf) (tmDeltaThy_idx_to_tt hdel)
      hinst (tmNormThy_idx_to_tt hnorm)
  | proofApp _ _ ihe ihf => exact .proofApp ihe ihf
  | termLam hp hsh _ ihe => exact .termLam hp hsh ihe
  | proofLam hinf hnorm _ ihe =>
    subst ht
    exact .proofLam (tmInferThy_idx_to_env hinf) (tmNormThy_idx_to_tt hnorm) ihe
  | typeApp hp _ hti ihe => exact .typeApp hp ihe hti
  | typeLam _ ihe => exact .typeLam ihe

/-- Exact transcription of `pf.check`. -/
inductive PfCheckThy : MThy → Ctx → Pf → Tm → Prop
  | mk {t : MThy} {d : UNat} {ts : TpList} {hs hs2 : TmList} {e : Pf} {p : Tm} :
      ctxSafeFn (.ctx d ts hs) = true → pfProt e = true →
      TmsFormedThy t d ts hs → TmsNormThy t hs hs2 →
      PfRefThy t (.ctx d ts hs2) e p →
      PfCheckThy t (.ctx d ts hs) e p

/-- Exact transcription of `pf.check.ref`. -/
def PfCheckRefThy (t : MThy) (c : Ctx) (e : Pf) (p : Tm) : Prop :=
  ctxSafeFn c = true ∧ pfProt e = true ∧ PfRefThy t c e p

/-- Exact transcription of `thm.check` over any `MThy`. -/
def ThmCheckThy (t : MThy) (p : Tm) (e : Pf) : Prop :=
  tmProt p = true ∧ pfProt e = true ∧ TmIsPropThy t .z .nil p ∧
    ∃ q, TmNormThy t p q ∧ PfRefThy t (.ctx .z .nil .nil) e q

theorem thmCheckThy_idx_to_idx {T : FullIdxThy} {p : Tm} {e : Pf}
    (h : ThmCheckThy (.idx T) p e) : ThmCheckIdx T.te T.kt.erase p e := by
  obtain ⟨hp, he, hprop, q, hnorm, href⟩ := h
  exact ⟨hp, he, tmIsPropThy_idx_to_env hprop, q, tmNormThy_idx_to_tt hnorm, pfRefThy_idx_to_idx href⟩

/-- Exact transcription of `pf.lazy` (`MegalodonKernel.module` lines 1180–1187):
`termLam` and `typeLam` are polymorphic in `t : MThy`, while the remaining 6 rules match `thy.idx`. -/
inductive PfLazyThy : MThy → Ctx → Pf → Tm → Prop
  | hyp {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {d : UNat} {ts : TpList} {hs : TmList} {i : UNat} {h : Tm} :
      TmsNth hs i h → PfLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) (.hyp i) h
  | known {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {c : Ctx} {n : Name} {p : Tm} :
      ktGetEntryFn kt n = .known p →
      PfLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) c (.known n) p
  | termApp {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {m pe : Tm}
      {a : Tp} {b r : Tm} :
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) e pe →
      WhnfHead tt pe (.all a b) →
      TmInferEnv ⟨ps, tt⟩ d ts m a →
      TmInst .z m b r →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) (.termApp e m) r
  | proofApp {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {c : Ctx} {e f : Pf} {pe p q pf : Tm} :
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) c e pe →
      WhnfHead tt pe (.imp p q) →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) c f pf →
      ConvLazy tt pf p .t →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) c (.proofApp e f) q
  | termLam {t : MThy} {d : UNat} {ts : TpList} {hs hs2 : TmList} {a : Tp} {e : Pf} {b : Tm} :
      TpPlain d a .t → TmsShift1 hs hs2 →
      PfLazyThy t (.ctx d (.cons a ts) hs2) e b →
      PfLazyThy t (.ctx d ts hs) (.termLam a e) (.all a b)
  | proofLam {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {d : UNat} {ts : TpList} {hs : TmList} {p q : Tm} {e : Pf} :
      TmInferEnv te d ts p .prop →
      PfLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) (.ctx d ts (.cons p hs)) e q →
      PfLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) (.proofLam p e) (.imp p q)
  | typeApp {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {a : Tp}
      {pe b r : Tm} :
      TpPlain d a .t →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) e pe →
      WhnfHead tt pe (.tall b) →
      TmTInst .z a b r →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) (.typeApp e a) r
  | typeLam {t : MThy} {d : UNat} {e : Pf} {q : Tm} :
      PfLazyThy t (.ctx (.s d) .nil .nil) e q →
      PfLazyThy t (.ctx d .nil .nil) (.typeLam e) (.typeAll q)

theorem pfLazyThy_idx {T : FullIdxThy} {c : Ctx} {e : Pf} {q : Tm}
    (h : PfLazyThy (.idx T) c e q) : PfLazy T.te T.kt.erase c e q := by
  generalize ht : MThy.idx T = t at h
  induction h with
  | hyp hn => cases ht; exact .hyp hn
  | known hk =>
    cases ht
    exact .known (ktGet_iff.mpr ((ktGetEntryFn_eq_erase _ _).symm.trans hk).symm)
  | termApp _ hwh hinf hinst ihe =>
    cases ht; exact .termApp (ihe rfl) hwh hinf hinst
  | proofApp _ hwh _ hconv ihe ihf =>
    cases ht; exact .proofApp (ihe rfl) hwh (ihf rfl) hconv
  | termLam hp hsh _ ihe =>
    exact .termLam hp hsh (ihe ht)
  | proofLam hinf _ ihe =>
    cases ht; exact .proofLam hinf (ihe rfl)
  | typeApp hp _ hwh hti ihe =>
    cases ht; exact .typeApp hp (ihe rfl) hwh hti
  | typeLam _ ihe =>
    exact .typeLam (ihe ht)

/-- Exact transcription of `pf.check.lazy`. -/
inductive PfCheckLazyThy : MThy → Ctx → Pf → Tm → Prop
  | mk {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {d : UNat} {ts : TpList} {hs : TmList} {e : Pf} {p : Tm} :
      ctxSafeFn (.ctx d ts hs) = true → pfProt e = true →
      TmsFormedEnv te d ts hs →
      PfLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) e p →
      PfCheckLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) (.ctx d ts hs) e p

theorem PfCheckLazyThy.toPfLazy {T : FullIdxThy} {c : Ctx} {e : Pf} {p : Tm}
    (h : PfCheckLazyThy (.idx T) c e p) : PfLazy T.te T.kt.erase c e p := by
  cases h with
  | mk _ _ _ hl => exact pfLazyThy_idx hl

/-- Exact transcription of `thm.check.lazy`. -/
inductive ThmCheckLazyThy : MThy → Tm → Pf → Prop
  | mk {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {p q : Tm} {e : Pf} :
      tmProt p = true → pfProt e = true →
      TmIsPropEnv ⟨ps, tt⟩ .z .nil p →
      PfLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) (.ctx .z .nil .nil) e q →
      ConvLazy tt q p .t →
      ThmCheckLazyThy (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) p e

theorem ThmCheckLazyThy.toThmCheckLazy {T : FullIdxThy} {p : Tm} {e : Pf}
    (h : ThmCheckLazyThy (.idx T) p e) : ThmCheckLazy T.te T.kt.erase p e := by
  cases h with
  | mk hp he hprop hlazy hconv => exact ⟨hp, he, hprop, _, pfLazyThy_idx hlazy, hconv⟩

/-- Exact transcription of `km.resolve` (`MegalodonKernel.module` lines 959–960). -/
inductive KmResolve (kt : KnownTrieMeta) : KnownMeta → KnownMeta → Prop
  | absent : KmResolve kt .absent .absent
  | entry {p : Tm} {auth : KnownAuth} {d d2 : Deps} :
      DepsResolve kt d d2 → KmResolve kt (.entry p auth d) (.entry p auth d2)

/-! ### 2.4 Operation-Specific Theory Extension Judgments & `SearchFullAdmitStep` Projections -/

/-- Exact specification of `thy.select-param` (`list` and `idx`). -/
inductive SelectParamStep : MThy → Name → Tp → MThy → Prop
  | listNew {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {a : Tp} :
      TpPoly .z a .t → ssParamFn ss n = .absent →
      SelectParamStep (.list ps rs ds ss) n a (.list ps rs ds (.cons (.param n a) ss))
  | listSame {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {a : Tp} :
      TpPoly .z a .t → ssParamFn ss n = .param a →
      SelectParamStep (.list ps rs ds ss) n a (.list ps rs ds ss)
  | idxNew {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {a : Tp} :
      TpPoly .z a .t → stGetFn sp n = .absent →
      SelectParamStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n a
        (.idx ⟨te, rs, nseq, kt, stPutFn sp n (.param a), sk⟩)
  | idxSame {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {a : Tp} :
      TpPoly .z a .t → stGetFn sp n = .param a →
      SelectParamStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n a
        (.idx ⟨te, rs, nseq, kt, sp, sk⟩)

theorem SelectParamStep.toSearch {T T' : FullIdxThy} {n : Name} {a : Tp}
    (h : SelectParamStep (.idx T) n a (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idxNew hp hs => exact .selectParamNew hp hs
  | idxSame hp hs => exact .selectParamSame hp hs

/-- Exact specification of `thy.select-known` (`list` and `idx`). -/
inductive SelectKnownStep : MThy → Name → Tm → MThy → Prop
  | listNew {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {p : Tm} :
      ssKnownFn ss n = .absent →
      SelectKnownStep (.list ps rs ds ss) n p (.list ps rs ds (.cons (.known n p) ss))
  | listSame {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {p : Tm} :
      ssKnownFn ss n = .known p →
      SelectKnownStep (.list ps rs ds ss) n p (.list ps rs ds ss)
  | idxNew {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {p : Tm} :
      stGetFn sk n = .absent →
      SelectKnownStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n p
        (.idx ⟨te, rs, nseq, kt, sp, stPutFn sk n (.known p)⟩)
  | idxSame {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {p : Tm} :
      stGetFn sk n = .known p →
      SelectKnownStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n p
        (.idx ⟨te, rs, nseq, kt, sp, sk⟩)

theorem SelectKnownStep.toSearch {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : SelectKnownStep (.idx T) n p (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idxNew hs => exact .selectKnownNew hs
  | idxSame hs => exact .selectKnownSame hs

/-- Exact specification of `thy.admit-param` (`list` and `idx`). -/
inductive AdmitParamStep : MThy → Name → Tp → MThy → Prop
  | list {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {a : Tp} :
      thyFreshTermFn (.list ps rs ds ss) n = true →
      TpPoly .z a .t →
      ssParamFn ss n = .param a →
      AdmitParamStep (.list ps rs ds ss) n a (.list ps rs (.cons (.param n a) ds) ss)
  | idx {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {n : Name} {a : Tp} :
      thyFreshTermFn (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n = true →
      TpPoly .z a .t →
      stGetFn sp n = .param a →
      AdmitParamStep (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n a
        (.idx ⟨⟨ps, ttPutFn tt n (.param a) nseq⟩, rs, .s nseq, kt, sp, sk⟩)

theorem AdmitParamStep.toSearch {T T' : FullIdxThy} {n : Name} {a : Tp}
    (h : AdmitParamStep (.idx T) n a (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idx hf hp hs => exact .admitParam (thyFreshTermFn_idx_true_iff.mp hf) hp hs

/-- Exact specification of `thy.admit-def` (`list` fresh/realize and `idx` fresh/realize).
Note: both realization clauses carry their exact reachability guard (`ChecksDS` / `Checks`). -/
inductive AdmitDefStep : MThy → Name → Tp → Tm → MThy → Prop
  | listFresh {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {a : Tp} {b : Tm} :
      thyFreshTermFn (.list ps rs ds ss) n = true →
      TpPoly .z a .t → tmProt b = true → TmNf b b →
      TmInferThy (.list ps rs ds ss) .z .nil b a →
      AdmitDefStep (.list ps rs ds ss) n a b (.list ps rs (.cons (.defn n a b) ds) ss)
  | listRealize {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {a : Tp} {b : Tm} :
      thyFreshTermFn (.list ps rs ds ss) n = false →
      thyTermFn (.list ps rs ds ss) n = .param a →
      TpPoly .z a .t → tmProt b = true → TmNf b b →
      TmInferThy (.list ps rs ds ss) .z .nil b a →
      ChecksDS ds n b .f →
      AdmitDefStep (.list ps rs ds ss) n a b (.list ps rs (.cons (.real n a b) ds) ss)
  | idxFresh {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {n : Name} {a : Tp} {b : Tm} :
      thyFreshTermFn (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n = true →
      TpPoly .z a .t → tmProt b = true → TmNf b b →
      TmInferEnv ⟨ps, tt⟩ .z .nil b a →
      AdmitDefStep (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n a b
        (.idx ⟨⟨ps, ttPutFn tt n (.defn a b) nseq⟩, rs, .s nseq, kt, sp, sk⟩)
  | idxRealize {ps : Prims} {tt : TermTrie} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta}
      {sp sk : SelTrie} {n : Name} {a : Tp} {b : Tm} :
      thyFreshTermFn (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n = false →
      ttGetFn tt n = .param a →
      TpPoly .z a .t → tmProt b = true → TmNf b b →
      TmInferEnv ⟨ps, tt⟩ .z .nil b a →
      IndexedReachabilityGuard.Checks tt n b .f →
      AdmitDefStep (.idx ⟨⟨ps, tt⟩, rs, nseq, kt, sp, sk⟩) n a b
        (.idx ⟨⟨ps, ttPutFn tt n (.defn a b) nseq⟩, rs, .s nseq, kt, sp, sk⟩)

theorem AdmitDefStep.toSearch {T T' : FullIdxThy} {n : Name} {a : Tp} {b : Tm}
    (h : AdmitDefStep (.idx T) n a b (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idxFresh hf hp hpr hnf hinf =>
    exact .admitDef (thyFreshTermFn_idx_true_iff.mp hf) hp hpr hnf hinf
  | idxRealize hnf hget hp hpr hnfB hinf hchk =>
    exact .admitDefRealizeSearch (thyFreshTermFn_idx_false_iff.mp hnf) hget
      hp hpr hnfB hinf hchk

/-- Exact specification of `thy.admit-axiom` (`list` and `idx`). -/
inductive AdmitAxiomStep : MThy → Name → Tm → MThy → Prop
  | list {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {p : Tm} :
      thyFreshKnownFn (.list ps rs ds ss) n = true →
      tmProt p = true → TmIsPropThy (.list ps rs ds ss) .z .nil p →
      ssKnownFn ss n = .known p →
      AdmitAxiomStep (.list ps rs ds ss) n p (.list ps rs (.cons (.axiom_ n p) ds) ss)
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {p : Tm} {ax : NameSet} :
      thyFreshKnownFn (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n = true →
      tmProt p = true → TmIsPropEnv te .z .nil p →
      stGetFn sk n = .known p →
      IndexedReachabilityGuard.Single n ax →
      AdmitAxiomStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n p
        (.idx ⟨te, rs, .s nseq, ktPutMetaFn kt n (.known p) .axiom_ ⟨ax, .nil⟩, sp, sk⟩)

theorem AdmitAxiomStep.toSearch {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : AdmitAxiomStep (.idx T) n p (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idx hf hpr hprop hs hsing =>
    rw [mgSingle_eq hsing]
    exact .admitAxiom (thyFreshKnownFn_idx_true_iff.mp hf) hpr hprop hs

/-- Exact specification of `thy.admit-hole` (`list` and `idx`). -/
inductive AdmitHoleStep : MThy → Name → Tm → MThy → Prop
  | list {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {p : Tm} :
      thyFreshKnownFn (.list ps rs ds ss) n = true →
      tmProt p = true → TmIsPropThy (.list ps rs ds ss) .z .nil p →
      AdmitHoleStep (.list ps rs ds ss) n p (.list ps rs (.cons (.hole n p) ds) ss)
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {p : Tm} {hs : NameSet} :
      thyFreshKnownFn (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n = true →
      tmProt p = true → TmIsPropEnv te .z .nil p →
      IndexedReachabilityGuard.Single n hs →
      AdmitHoleStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n p
        (.idx ⟨te, rs, .s nseq, ktPutMetaFn kt n (.known p) .hole ⟨.nil, hs⟩, sp, sk⟩)

theorem AdmitHoleStep.toSearch {T T' : FullIdxThy} {n : Name} {p : Tm}
    (h : AdmitHoleStep (.idx T) n p (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idx hf hpr hprop hsing =>
    rw [mgSingle_eq hsing]
    exact .admitHole (thyFreshKnownFn_idx_true_iff.mp hf) hpr hprop

/-- Exact specification of `thy.fill-hole` (`idx`). -/
inductive FillHoleStep : MThy → Name → Pf → MThy → Prop
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {e : Pf} {p : Tm} {d0 d1 : Deps} {axs hs : NameSet} :
      ktGetMetaFn kt n = .entry p .hole d0 →
      ThmCheckLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) p e →
      PfDeps kt e d1 →
      DepsResolve kt d1 ⟨axs, hs⟩ →
      IndexedReachabilityGuard.Has hs n .f →
      FillHoleStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n e
        (.idx ⟨te, rs, .s nseq, ktPutMetaFn kt n (.known p) .thm ⟨axs, hs⟩, sp, sk⟩)

theorem FillHoleStep.toSearch {T T' : FullIdxThy} {n : Name} {e : Pf}
    (h : FillHoleStep (.idx T) n e (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idx hm hthm hdeps hres hnhas =>
    exact .fillHole hm hthm.toThmCheckLazy hdeps hres (mgHas_false hnhas)

/-- Exact specification of `thy.admit-thm` (`list` and `idx`). -/
inductive AdmitThmStep : MThy → Name → Tm → Pf → MThy → Prop
  | list {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {n : Name} {p : Tm} {e : Pf} :
      thyFreshKnownFn (.list ps rs ds ss) n = true →
      ThmCheckThy (.list ps rs ds ss) p e →
      AdmitThmStep (.list ps rs ds ss) n p e (.list ps rs (.cons (.thm n p) ds) ss)
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {p : Tm} {e : Pf} {d1 d2 : Deps} :
      thyFreshKnownFn (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n = true →
      ThmCheckLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) p e →
      PfDeps kt e d1 →
      DepsResolve kt d1 d2 →
      AdmitThmStep (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n p e
        (.idx ⟨te, rs, .s nseq, ktPutMetaFn kt n (.known p) .thm d2, sp, sk⟩)

theorem AdmitThmStep.toSearch {T T' : FullIdxThy} {n : Name} {p : Tm} {e : Pf}
    (h : AdmitThmStep (.idx T) n p e (.idx T')) : SearchFullAdmitStep T T' := by
  cases h with
  | idx hf hthm hdeps hres =>
    exact .admitThm (thyFreshKnownFn_idx_true_iff.mp hf) hthm.toThmCheckLazy hdeps hres

/-- Exact specification of `thy.check-thm-deps` (`idx`). -/
inductive CheckThmDepsOk : MThy → Tm → Pf → Deps → Prop
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {p : Tm} {e : Pf} {d1 d2 : Deps} :
      ThmCheckLazyThy (.idx ⟨te, rs, nseq, kt, sp, sk⟩) p e →
      PfDeps kt e d1 → DepsResolve kt d1 d2 →
      CheckThmDepsOk (.idx ⟨te, rs, nseq, kt, sp, sk⟩) p e d2

/-- Exact specification of `thy.known-meta` (`idx`). -/
inductive ThyKnownMetaOk : MThy → Name → KnownMeta → Prop
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie}
      {n : Name} {m r : KnownMeta} :
      ktGetMetaFn kt n = m → KmResolve kt m r →
      ThyKnownMetaOk (.idx ⟨te, rs, nseq, kt, sp, sk⟩) n r

/-- Exact specification of `thy.conjecture` (`list` and `idx`). -/
inductive ThyConjectureOk : MThy → Tm → Prop
  | list {ps : Prims} {rs : Names} {ds : Decls} {ss : Sels} {p : Tm} :
      tmProt p = true → TmIsPropThy (.list ps rs ds ss) .z .nil p →
      ThyConjectureOk (.list ps rs ds ss) p
  | idx {te : TermEnv} {rs : Names} {nseq : UNat} {kt : KnownTrieMeta} {sp sk : SelTrie} {p : Tm} :
      tmProt p = true → TmIsPropEnv te .z .nil p →
      ThyConjectureOk (.idx ⟨te, rs, nseq, kt, sp, sk⟩) p

theorem ThyConjectureOk.toIsPropThy {t : MThy} {p : Tm} (h : ThyConjectureOk t p) :
    tmProt p = true ∧ TmIsPropThy t .z .nil p := by
  cases h with
  | list hp hprop => exact ⟨hp, hprop⟩
  | idx hp hprop => exact ⟨hp, tmIsPropEnv_to_thy hprop⟩

/-! ## Section 3: Complete 36-Sort Value Universe (`MgVal`) and O(1) Projections -/

/-- Complete typed value universe covering all 36 sorts of `MegalodonKernel.module`.
(No `deriving DecidableEq, Repr` on this 36-constructor sum to keep elaboration fast.) -/
inductive MgVal where
  | nat (v : UNat)
  | bool (v : MBool)
  | cmp (v : Cmp)
  | yes (v : Unit)
  | name (v : Name)
  | names (v : Names)
  | tp (v : Tp)
  | tm (v : Tm)
  | pf (v : Pf)
  | tpList (v : TpList)
  | tmList (v : TmList)
  | ctx (v : Ctx)
  | primEntry (v : PrimEntry)
  | prims (v : Prims)
  | decl (v : KernelReachabilityAndPrims.Decl)
  | decls (v : Decls)
  | sel (v : Sel)
  | sels (v : Sels)
  | thy (v : MThy)
  | termEntry (v : TermEntry)
  | knownEntry (v : KnownEntry)
  | selEntry (v : SelEntry)
  | knownAuth (v : KnownAuth)
  | nameSet (v : NameSet)
  | deps (v : Deps)
  | knownMeta (v : KnownMeta)
  | termTrie (v : TermTrie)
  | knownTrie (v : KnownTrieMeta)
  | selTrie (v : SelTrie)
  | termEnv (v : TermEnv)
  | termRanked (v : TermRanked)
  | spArg (v : SpArg)
  | spine (v : Spine)
  | whnf (v : Whnf)
  | whClass (v : WhClass)
  | reachRes (v : IndexedReachabilityGuard.Result)

namespace MgVal

def asNat? : MgVal → Option UNat | .nat v => some v | _ => none
theorem asNat?_eq_some {v : MgVal} {x : UNat} : v.asNat? = some x ↔ v = .nat x := by
  cases v <;> simp [asNat?]
theorem asNat?_nat (x : UNat) : (MgVal.nat x).asNat? = some x := rfl

def asBool? : MgVal → Option MBool | .bool v => some v | _ => none
theorem asBool?_eq_some {v : MgVal} {x : MBool} : v.asBool? = some x ↔ v = .bool x := by
  cases v <;> simp [asBool?]
theorem asBool?_bool (x : MBool) : (MgVal.bool x).asBool? = some x := rfl

def asCmp? : MgVal → Option Cmp | .cmp v => some v | _ => none
theorem asCmp?_eq_some {v : MgVal} {x : Cmp} : v.asCmp? = some x ↔ v = .cmp x := by
  cases v <;> simp [asCmp?]
theorem asCmp?_cmp (x : Cmp) : (MgVal.cmp x).asCmp? = some x := rfl

def asYes? : MgVal → Option Unit | .yes v => some v | _ => none
theorem asYes?_eq_some {v : MgVal} {x : Unit} : v.asYes? = some x ↔ v = .yes x := by
  cases v <;> simp [asYes?]
theorem asYes?_yes (x : Unit) : (MgVal.yes x).asYes? = some x := rfl

def asName? : MgVal → Option Name | .name v => some v | _ => none
theorem asName?_eq_some {v : MgVal} {x : Name} : v.asName? = some x ↔ v = .name x := by
  cases v <;> simp [asName?]
theorem asName?_name (x : Name) : (MgVal.name x).asName? = some x := rfl

def asNames? : MgVal → Option Names | .names v => some v | _ => none
theorem asNames?_eq_some {v : MgVal} {x : Names} : v.asNames? = some x ↔ v = .names x := by
  cases v <;> simp [asNames?]
theorem asNames?_names (x : Names) : (MgVal.names x).asNames? = some x := rfl

def asTp? : MgVal → Option Tp | .tp v => some v | _ => none
theorem asTp?_eq_some {v : MgVal} {x : Tp} : v.asTp? = some x ↔ v = .tp x := by
  cases v <;> simp [asTp?]
theorem asTp?_tp (x : Tp) : (MgVal.tp x).asTp? = some x := rfl

def asTm? : MgVal → Option Tm | .tm v => some v | _ => none
theorem asTm?_eq_some {v : MgVal} {x : Tm} : v.asTm? = some x ↔ v = .tm x := by
  cases v <;> simp [asTm?]
theorem asTm?_tm (x : Tm) : (MgVal.tm x).asTm? = some x := rfl

def asPf? : MgVal → Option Pf | .pf v => some v | _ => none
theorem asPf?_eq_some {v : MgVal} {x : Pf} : v.asPf? = some x ↔ v = .pf x := by
  cases v <;> simp [asPf?]
theorem asPf?_pf (x : Pf) : (MgVal.pf x).asPf? = some x := rfl

def asTpList? : MgVal → Option TpList | .tpList v => some v | _ => none
theorem asTpList?_eq_some {v : MgVal} {x : TpList} : v.asTpList? = some x ↔ v = .tpList x := by
  cases v <;> simp [asTpList?]
theorem asTpList?_tpList (x : TpList) : (MgVal.tpList x).asTpList? = some x := rfl

def asTmList? : MgVal → Option TmList | .tmList v => some v | _ => none
theorem asTmList?_eq_some {v : MgVal} {x : TmList} : v.asTmList? = some x ↔ v = .tmList x := by
  cases v <;> simp [asTmList?]
theorem asTmList?_tmList (x : TmList) : (MgVal.tmList x).asTmList? = some x := rfl

def asCtx? : MgVal → Option Ctx | .ctx v => some v | _ => none
theorem asCtx?_eq_some {v : MgVal} {x : Ctx} : v.asCtx? = some x ↔ v = .ctx x := by
  cases v <;> simp [asCtx?]
theorem asCtx?_ctx (x : Ctx) : (MgVal.ctx x).asCtx? = some x := rfl

def asPrimEntry? : MgVal → Option PrimEntry | .primEntry v => some v | _ => none
theorem asPrimEntry?_eq_some {v : MgVal} {x : PrimEntry} :
    v.asPrimEntry? = some x ↔ v = .primEntry x := by
  cases v <;> simp [asPrimEntry?]
theorem asPrimEntry?_primEntry (x : PrimEntry) : (MgVal.primEntry x).asPrimEntry? = some x := rfl

def asPrims? : MgVal → Option Prims | .prims v => some v | _ => none
theorem asPrims?_eq_some {v : MgVal} {x : Prims} : v.asPrims? = some x ↔ v = .prims x := by
  cases v <;> simp [asPrims?]
theorem asPrims?_prims (x : Prims) : (MgVal.prims x).asPrims? = some x := rfl

def asDecl? : MgVal → Option KernelReachabilityAndPrims.Decl | .decl v => some v | _ => none
theorem asDecl?_eq_some {v : MgVal} {x : KernelReachabilityAndPrims.Decl} :
    v.asDecl? = some x ↔ v = .decl x := by
  cases v <;> simp [asDecl?]
theorem asDecl?_decl (x : KernelReachabilityAndPrims.Decl) :
    (MgVal.decl x).asDecl? = some x := rfl

def asDecls? : MgVal → Option Decls | .decls v => some v | _ => none
theorem asDecls?_eq_some {v : MgVal} {x : Decls} : v.asDecls? = some x ↔ v = .decls x := by
  cases v <;> simp [asDecls?]
theorem asDecls?_decls (x : Decls) : (MgVal.decls x).asDecls? = some x := rfl

def asSel? : MgVal → Option Sel | .sel v => some v | _ => none
theorem asSel?_eq_some {v : MgVal} {x : Sel} : v.asSel? = some x ↔ v = .sel x := by
  cases v <;> simp [asSel?]
theorem asSel?_sel (x : Sel) : (MgVal.sel x).asSel? = some x := rfl

def asSels? : MgVal → Option Sels | .sels v => some v | _ => none
theorem asSels?_eq_some {v : MgVal} {x : Sels} : v.asSels? = some x ↔ v = .sels x := by
  cases v <;> simp [asSels?]
theorem asSels?_sels (x : Sels) : (MgVal.sels x).asSels? = some x := rfl

def asThy? : MgVal → Option MThy | .thy v => some v | _ => none
theorem asThy?_eq_some {v : MgVal} {x : MThy} : v.asThy? = some x ↔ v = .thy x := by
  cases v <;> simp [asThy?]
theorem asThy?_thy (x : MThy) : (MgVal.thy x).asThy? = some x := rfl

def asTermEntry? : MgVal → Option TermEntry | .termEntry v => some v | _ => none
theorem asTermEntry?_eq_some {v : MgVal} {x : TermEntry} :
    v.asTermEntry? = some x ↔ v = .termEntry x := by
  cases v <;> simp [asTermEntry?]
theorem asTermEntry?_termEntry (x : TermEntry) : (MgVal.termEntry x).asTermEntry? = some x := rfl

def asKnownEntry? : MgVal → Option KnownEntry | .knownEntry v => some v | _ => none
theorem asKnownEntry?_eq_some {v : MgVal} {x : KnownEntry} :
    v.asKnownEntry? = some x ↔ v = .knownEntry x := by
  cases v <;> simp [asKnownEntry?]
theorem asKnownEntry?_knownEntry (x : KnownEntry) :
    (MgVal.knownEntry x).asKnownEntry? = some x := rfl

def asSelEntry? : MgVal → Option SelEntry | .selEntry v => some v | _ => none
theorem asSelEntry?_eq_some {v : MgVal} {x : SelEntry} :
    v.asSelEntry? = some x ↔ v = .selEntry x := by
  cases v <;> simp [asSelEntry?]
theorem asSelEntry?_selEntry (x : SelEntry) : (MgVal.selEntry x).asSelEntry? = some x := rfl

def asKnownAuth? : MgVal → Option KnownAuth | .knownAuth v => some v | _ => none
theorem asKnownAuth?_eq_some {v : MgVal} {x : KnownAuth} :
    v.asKnownAuth? = some x ↔ v = .knownAuth x := by
  cases v <;> simp [asKnownAuth?]
theorem asKnownAuth?_knownAuth (x : KnownAuth) : (MgVal.knownAuth x).asKnownAuth? = some x := rfl

def asNameSet? : MgVal → Option NameSet | .nameSet v => some v | _ => none
theorem asNameSet?_eq_some {v : MgVal} {x : NameSet} :
    v.asNameSet? = some x ↔ v = .nameSet x := by
  cases v <;> simp [asNameSet?]
theorem asNameSet?_nameSet (x : NameSet) : (MgVal.nameSet x).asNameSet? = some x := rfl

def asDeps? : MgVal → Option Deps | .deps v => some v | _ => none
theorem asDeps?_eq_some {v : MgVal} {x : Deps} : v.asDeps? = some x ↔ v = .deps x := by
  cases v <;> simp [asDeps?]
theorem asDeps?_deps (x : Deps) : (MgVal.deps x).asDeps? = some x := rfl

def asKnownMeta? : MgVal → Option KnownMeta | .knownMeta v => some v | _ => none
theorem asKnownMeta?_eq_some {v : MgVal} {x : KnownMeta} :
    v.asKnownMeta? = some x ↔ v = .knownMeta x := by
  cases v <;> simp [asKnownMeta?]
theorem asKnownMeta?_knownMeta (x : KnownMeta) : (MgVal.knownMeta x).asKnownMeta? = some x := rfl

def asTermTrie? : MgVal → Option TermTrie | .termTrie v => some v | _ => none
theorem asTermTrie?_eq_some {v : MgVal} {x : TermTrie} :
    v.asTermTrie? = some x ↔ v = .termTrie x := by
  cases v <;> simp [asTermTrie?]
theorem asTermTrie?_termTrie (x : TermTrie) : (MgVal.termTrie x).asTermTrie? = some x := rfl

def asKnownTrie? : MgVal → Option KnownTrieMeta | .knownTrie v => some v | _ => none
theorem asKnownTrie?_eq_some {v : MgVal} {x : KnownTrieMeta} :
    v.asKnownTrie? = some x ↔ v = .knownTrie x := by
  cases v <;> simp [asKnownTrie?]
theorem asKnownTrie?_knownTrie (x : KnownTrieMeta) :
    (MgVal.knownTrie x).asKnownTrie? = some x := rfl

def asSelTrie? : MgVal → Option SelTrie | .selTrie v => some v | _ => none
theorem asSelTrie?_eq_some {v : MgVal} {x : SelTrie} :
    v.asSelTrie? = some x ↔ v = .selTrie x := by
  cases v <;> simp [asSelTrie?]
theorem asSelTrie?_selTrie (x : SelTrie) : (MgVal.selTrie x).asSelTrie? = some x := rfl

def asTermEnv? : MgVal → Option TermEnv | .termEnv v => some v | _ => none
theorem asTermEnv?_eq_some {v : MgVal} {x : TermEnv} :
    v.asTermEnv? = some x ↔ v = .termEnv x := by
  cases v <;> simp [asTermEnv?]
theorem asTermEnv?_termEnv (x : TermEnv) : (MgVal.termEnv x).asTermEnv? = some x := rfl

def asTermRanked? : MgVal → Option TermRanked | .termRanked v => some v | _ => none
theorem asTermRanked?_eq_some {v : MgVal} {x : TermRanked} :
    v.asTermRanked? = some x ↔ v = .termRanked x := by
  cases v <;> simp [asTermRanked?]
theorem asTermRanked?_termRanked (x : TermRanked) :
    (MgVal.termRanked x).asTermRanked? = some x := rfl

def asSpArg? : MgVal → Option SpArg | .spArg v => some v | _ => none
theorem asSpArg?_eq_some {v : MgVal} {x : SpArg} : v.asSpArg? = some x ↔ v = .spArg x := by
  cases v <;> simp [asSpArg?]
theorem asSpArg?_spArg (x : SpArg) : (MgVal.spArg x).asSpArg? = some x := rfl

def asSpine? : MgVal → Option Spine | .spine v => some v | _ => none
theorem asSpine?_eq_some {v : MgVal} {x : Spine} : v.asSpine? = some x ↔ v = .spine x := by
  cases v <;> simp [asSpine?]
theorem asSpine?_spine (x : Spine) : (MgVal.spine x).asSpine? = some x := rfl

def asWhnf? : MgVal → Option Whnf | .whnf v => some v | _ => none
theorem asWhnf?_eq_some {v : MgVal} {x : Whnf} : v.asWhnf? = some x ↔ v = .whnf x := by
  cases v <;> simp [asWhnf?]
theorem asWhnf?_whnf (x : Whnf) : (MgVal.whnf x).asWhnf? = some x := rfl

def asWhClass? : MgVal → Option WhClass | .whClass v => some v | _ => none
theorem asWhClass?_eq_some {v : MgVal} {x : WhClass} :
    v.asWhClass? = some x ↔ v = .whClass x := by
  cases v <;> simp [asWhClass?]
theorem asWhClass?_whClass (x : WhClass) : (MgVal.whClass x).asWhClass? = some x := rfl

def asReachRes? : MgVal → Option IndexedReachabilityGuard.Result
  | .reachRes v => some v | _ => none
theorem asReachRes?_eq_some {v : MgVal} {x : IndexedReachabilityGuard.Result} :
    v.asReachRes? = some x ↔ v = .reachRes x := by
  cases v <;> simp [asReachRes?]
theorem asReachRes?_reachRes (x : IndexedReachabilityGuard.Result) :
    (MgVal.reachRes x).asReachRes? = some x := rfl

end MgVal

/-! ## Section 4: Flat O(1)-Projection Constructor Decoder (`mgEvalCon`, all 98 constructors) -/

/-- Flat constructor decoder covering all 98 data constructors of `MegalodonKernel.module`.
Uses O(1) `MgVal.asX?` projections to avoid quadratic multi-argument case-split trees. -/
def mgEvalCon : String → List MgVal → Option MgVal
  -- Nat (2)
  | "nat.z", [] => some (.nat .z)
  | "nat.s", [v] => do let n ← v.asNat?; some (.nat (.s n))
  -- Bool (2)
  | "bool.t", [] => some (.bool .t)
  | "bool.f", [] => some (.bool .f)
  -- Cmp (3)
  | "cmp.lt", [] => some (.cmp .lt)
  | "cmp.eq", [] => some (.cmp .eq)
  | "cmp.gt", [] => some (.cmp .gt)
  -- Yes (1)
  | "yes", [] => some (.yes ())
  -- Name (3)
  | "nm.nil", [] => some (.name .nil)
  | "nm.o", [v] => do let n ← v.asName?; some (.name (.o n))
  | "nm.i", [v] => do let n ← v.asName?; some (.name (.i n))
  -- Names (2)
  | "names.nil", [] => some (.names .nil)
  | "names.cons", [v1, v2] => do
      let n ← v1.asName?; let rest ← v2.asNames?; some (.names (.cons n rest))
  -- Tp (5)
  | "Tp.var", [v] => do let i ← v.asNat?; some (.tp (.var i))
  | "Tp.prop", [] => some (.tp .prop)
  | "Tp.base", [v] => do let i ← v.asNat?; some (.tp (.base i))
  | "Tp.arr", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTp?; some (.tp (.arr a b))
  | "Tp.all", [v] => do let a ← v.asTp?; some (.tp (.all a))
  -- TpList (2)
  | "tps.nil", [] => some (.tpList .nil)
  | "tps.cons", [v1, v2] => do
      let a ← v1.asTp?; let rest ← v2.asTpList?; some (.tpList (.cons a rest))
  -- Tm (10)
  | "Tm.db", [v] => do let i ← v.asNat?; some (.tm (.db i))
  | "Tm.named", [v] => do let n ← v.asName?; some (.tm (.named n))
  | "Tm.prim", [v] => do let i ← v.asNat?; some (.tm (.prim i))
  | "Tm.app", [v1, v2] => do let f ← v1.asTm?; let x ← v2.asTm?; some (.tm (.app f x))
  | "Tm.lam", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTm?; some (.tm (.lam a b))
  | "Tm.imp", [v1, v2] => do let p ← v1.asTm?; let q ← v2.asTm?; some (.tm (.imp p q))
  | "Tm.all", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTm?; some (.tm (.all a b))
  | "Tm.typeApp", [v1, v2] => do let f ← v1.asTm?; let a ← v2.asTp?; some (.tm (.typeApp f a))
  | "Tm.typeLam", [v] => do let b ← v.asTm?; some (.tm (.typeLam b))
  | "Tm.typeAll", [v] => do let b ← v.asTm?; some (.tm (.typeAll b))
  -- ReachRes (2)
  | "reach.hit", [] => some (.reachRes .hit)
  | "reach.miss", [v] => do let s ← v.asNameSet?; some (.reachRes (.miss s))
  -- TmList (2)
  | "tms.nil", [] => some (.tmList .nil)
  | "tms.cons", [v1, v2] => do
      let m ← v1.asTm?; let rest ← v2.asTmList?; some (.tmList (.cons m rest))
  -- Pf (8)
  | "Pf.hyp", [v] => do let i ← v.asNat?; some (.pf (.hyp i))
  | "Pf.known", [v] => do let n ← v.asName?; some (.pf (.known n))
  | "Pf.termApp", [v1, v2] => do let d ← v1.asPf?; let m ← v2.asTm?; some (.pf (.termApp d m))
  | "Pf.proofApp", [v1, v2] => do let d ← v1.asPf?; let e ← v2.asPf?; some (.pf (.proofApp d e))
  | "Pf.proofLam", [v1, v2] => do let p ← v1.asTm?; let d ← v2.asPf?; some (.pf (.proofLam p d))
  | "Pf.termLam", [v1, v2] => do let a ← v1.asTp?; let d ← v2.asPf?; some (.pf (.termLam a d))
  | "Pf.typeApp", [v1, v2] => do let d ← v1.asPf?; let a ← v2.asTp?; some (.pf (.typeApp d a))
  | "Pf.typeLam", [v] => do let d ← v.asPf?; some (.pf (.typeLam d))
  -- Ctx (1)
  | "ctx", [v1, v2, v3] => do
      let d ← v1.asNat?; let ts ← v2.asTpList?; let hs ← v3.asTmList?; some (.ctx (.ctx d ts hs))
  -- PrimEntry (2)
  | "prim.none", [] => some (.primEntry .none)
  | "prim.some", [v] => do let a ← v.asTp?; some (.primEntry (.some a))
  -- Prims (2)
  | "prims.nil", [] => some (.prims .nil)
  | "prims.cons", [v1, v2] => do
      let e ← v1.asPrimEntry?; let rest ← v2.asPrims?; some (.prims (.cons e rest))
  -- Decl (6)
  | "d.param", [v1, v2] => do let n ← v1.asName?; let a ← v2.asTp?; some (.decl (.param n a))
  | "d.def", [v1, v2, v3] => do
      let n ← v1.asName?; let a ← v2.asTp?; let b ← v3.asTm?; some (.decl (.defn n a b))
  | "d.real", [v1, v2, v3] => do
      let n ← v1.asName?; let a ← v2.asTp?; let b ← v3.asTm?; some (.decl (.real n a b))
  | "d.axiom", [v1, v2] => do let n ← v1.asName?; let p ← v2.asTm?; some (.decl (.axiom_ n p))
  | "d.hole", [v1, v2] => do let n ← v1.asName?; let p ← v2.asTm?; some (.decl (.hole n p))
  | "d.thm", [v1, v2] => do let n ← v1.asName?; let p ← v2.asTm?; some (.decl (.thm n p))
  -- Decls (2)
  | "ds.nil", [] => some (.decls .nil)
  | "ds.cons", [v1, v2] => do
      let d ← v1.asDecl?; let rest ← v2.asDecls?; some (.decls (.cons d rest))
  -- Sel (2)
  | "sel.param", [v1, v2] => do let n ← v1.asName?; let a ← v2.asTp?; some (.sel (.param n a))
  | "sel.known", [v1, v2] => do let n ← v1.asName?; let p ← v2.asTm?; some (.sel (.known n p))
  -- Sels (2)
  | "ss.nil", [] => some (.sels .nil)
  | "ss.cons", [v1, v2] => do
      let s ← v1.asSel?; let rest ← v2.asSels?; some (.sels (.cons s rest))
  -- Thy (2)
  | "thy", [v1, v2, v3, v4] => do
      let ps ← v1.asPrims?; let rs ← v2.asNames?; let ds ← v3.asDecls?; let ss ← v4.asSels?
      some (.thy (.list ps rs ds ss))
  | "thy.idx", [v1, v2, v3, v4, v5, v6] => do
      let te ← v1.asTermEnv?; let rs ← v2.asNames?; let nseq ← v3.asNat?
      let kt ← v4.asKnownTrie?; let sp ← v5.asSelTrie?; let sk ← v6.asSelTrie?
      some (.thy (.idx ⟨te, rs, nseq, kt, sp, sk⟩))
  -- TermEntry (3)
  | "te.absent", [] => some (.termEntry .absent)
  | "te.param", [v] => do let a ← v.asTp?; some (.termEntry (.param a))
  | "te.def", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTm?; some (.termEntry (.defn a b))
  -- KnownEntry (2)
  | "ke.absent", [] => some (.knownEntry .absent)
  | "ke.known", [v] => do let p ← v.asTm?; some (.knownEntry (.known p))
  -- SelEntry (3)
  | "se.absent", [] => some (.selEntry .absent)
  | "se.param", [v] => do let a ← v.asTp?; some (.selEntry (.param a))
  | "se.known", [v] => do let p ← v.asTm?; some (.selEntry (.known p))
  -- KnownAuth (3)
  | "ka.axiom", [] => some (.knownAuth .axiom_)
  | "ka.hole", [] => some (.knownAuth .hole)
  | "ka.thm", [] => some (.knownAuth .thm)
  -- NameSet (2)
  | "ns.nil", [] => some (.nameSet .nil)
  | "ns.node", [v1, v2, v3] => do
      let p ← v1.asBool?; let l ← v2.asNameSet?; let r ← v3.asNameSet?
      some (.nameSet (.node p l r))
  -- Deps (1)
  | "deps", [v1, v2] => do
      let axs ← v1.asNameSet?; let hs ← v2.asNameSet?; some (.deps ⟨axs, hs⟩)
  -- KnownMeta (2)
  | "km.absent", [] => some (.knownMeta .absent)
  | "km.entry", [v1, v2, v3] => do
      let p ← v1.asTm?; let auth ← v2.asKnownAuth?; let d ← v3.asDeps?
      some (.knownMeta (.entry p auth d))
  -- TermTrie (2)
  | "tt.nil", [] => some (.termTrie .nil)
  | "tt.node", [v1, v2, v3, v4] => do
      let e ← v1.asTermEntry?; let rk ← v2.asNat?; let l ← v3.asTermTrie?; let r ← v4.asTermTrie?
      some (.termTrie (.node e rk l r))
  -- KnownTrie (2)
  | "kt.nil", [] => some (.knownTrie .nil)
  | "kt.node", [v1, v2, v3, v4, v5] => do
      let e ← v1.asKnownEntry?; let auth ← v2.asKnownAuth?; let d ← v3.asDeps?
      let l ← v4.asKnownTrie?; let r ← v5.asKnownTrie?
      some (.knownTrie (.node e auth d l r))
  -- SelTrie (2)
  | "st.nil", [] => some (.selTrie .nil)
  | "st.node", [v1, v2, v3] => do
      let e ← v1.asSelEntry?; let l ← v2.asSelTrie?; let r ← v3.asSelTrie?
      some (.selTrie (.node e l r))
  -- TermEnv (1)
  | "tenv", [v1, v2] => do
      let ps ← v1.asPrims?; let tt ← v2.asTermTrie?; some (.termEnv ⟨ps, tt⟩)
  -- TermRanked (3)
  | "tr.absent", [] => some (.termRanked .absent)
  | "tr.param", [v] => do let a ← v.asTp?; some (.termRanked (.param a))
  | "tr.def", [v1, v2, v3] => do
      let rk ← v1.asNat?; let a ← v2.asTp?; let b ← v3.asTm?; some (.termRanked (.defn rk a b))
  -- SpArg (2)
  | "spa.tm", [v] => do let x ← v.asTm?; some (.spArg (.tm x))
  | "spa.tp", [v] => do let a ← v.asTp?; some (.spArg (.tp a))
  -- Spine (2)
  | "sp.nil", [] => some (.spine .nil)
  | "sp.cons", [v1, v2] => do
      let a ← v1.asSpArg?; let rest ← v2.asSpine?; some (.spine (.cons a rest))
  -- Whnf (1)
  | "wh", [v1, v2] => do let h ← v1.asTm?; let sp ← v2.asSpine?; some (.whnf (.wh h sp))
  -- WhClass (6)
  | "whc.lam", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTm?; some (.whClass (.lam a b))
  | "whc.tlam", [v] => do let b ← v.asTm?; some (.whClass (.tlam b))
  | "whc.imp", [v1, v2] => do let p ← v1.asTm?; let q ← v2.asTm?; some (.whClass (.imp p q))
  | "whc.all", [v1, v2] => do let a ← v1.asTp?; let b ← v2.asTm?; some (.whClass (.all a b))
  | "whc.tall", [v] => do let b ← v.asTm?; some (.whClass (.tall b))
  | "whc.neu", [v1, v2] => do let h ← v1.asTm?; let sp ← v2.asSpine?; some (.whClass (.neu h sp))
  | _, _ => none

/-! ## Section 5: Complete 164-Head Soundness Specification (`MgHeadSound`) -/

/-- Complete head-indexed soundness specification covering **all 164 judgment heads** of
`MegalodonKernel.module` with honest mathematical statements and **`| _, _, _ => False`** catch-all
(zero heads fall through to `True`). -/
def MgHeadSound : String → List MgVal → Option MgVal → Prop
  -- ── Slice 01: Nat, Bool, Name, Names, Tp, TpList ────────────────────────────────────────────
  | "nat.cmp", vs, ow => ∀ a b, vs = [.nat a, .nat b] → ∃ r, ow = some (.cmp r) ∧ (NatCmp a b r)
  | "nat.eq", vs, ow => ∀ a b, vs = [.nat a, .nat b] → ∃ r, ow = some (.bool r) ∧ (NatEq a b r)
  | "nat.add", vs, ow => ∀ a b, vs = [.nat a, .nat b] → ∃ r, ow = some (.nat r) ∧ (NatAdd a b r)
  | "nat.max", vs, ow => ∀ a b, vs = [.nat a, .nat b] → ∃ r, ow = some (.nat r) ∧ (NatMax a b r)
  | "nat.max.cmp", vs, ow => ∀ o a b, vs = [.cmp o, .nat a, .nat b] → ∃ r, ow = some (.nat r) ∧ (NatMaxCmp o a b r)
  | "nat.pred0", vs, ow => ∀ n, vs = [.nat n] → ∃ r, ow = some (.nat r) ∧ (NatPred0 n r)
  | "bool.and", vs, ow => ∀ a b, vs = [.bool a, .bool b] → ∃ r, ow = some (.bool r) ∧ (BoolAnd a b r)
  | "bool.or", vs, ow => ∀ a b, vs = [.bool a, .bool b] → ∃ r, ow = some (.bool r) ∧ (BoolOr a b r)
  | "bool.not", vs, ow => ∀ a, vs = [.bool a] → ∃ r, ow = some (.bool r) ∧ (BoolNot a r)
  | "bool.eq", vs, ow => ∀ a b, vs = [.bool a, .bool b] → ∃ r, ow = some (.bool r) ∧ (BoolEq a b r)
  | "name.eq", vs, ow => ∀ a b, vs = [.name a, .name b] → ∃ r, ow = some (.bool r) ∧ (NameEq a b r)
  | "names.has", vs, ow => ∀ l n, vs = [.names l, .name n] → ow = some (.bool (ofBool (namesHasFn l n)))
  | "tp.shift", vs, ow => ∀ c k a, vs = [.nat c, .nat k, .tp a] → ∃ r, ow = some (.tp r) ∧ (TpShift c k a r)
  | "tp.down", vs, ow => ∀ c a, vs = [.nat c, .tp a] → ∃ r, ow = some (.tp r) ∧ (TpDown c a r)
  | "tp.inst", vs, ow => ∀ d b a, vs = [.nat d, .tp b, .tp a] → ∃ r, ow = some (.tp r) ∧ (TpInst d b a r)
  | "tp.plain", vs, ow => ∀ d a, vs = [.nat d, .tp a] → ∃ r, ow = some (.bool r) ∧ (TpPlain d a r)
  | "tp.poly", vs, ow => ∀ d a, vs = [.nat d, .tp a] → ∃ r, ow = some (.bool r) ∧ (TpPoly d a r)
  | "tp.free", vs, ow => ∀ k a, vs = [.nat k, .tp a] → ∃ r, ow = some (.bool r) ∧ (TpFree k a r)
  | "tp.tag", vs, ow => ∀ a, vs = [.tp a] → ∃ r, ow = some (.nat r) ∧ (TpTag a r)
  | "tp.eq", vs, ow => ∀ a b, vs = [.tp a, .tp b] → ∃ r, ow = some (.bool r) ∧ (TpEq a b r)
  | "tps.nth", vs, ow => ∀ l i, vs = [.tpList l, .nat i] → ∃ r, ow = some (.tp r) ∧ (TpsNth l i r)
  | "tps.len", vs, ow => ∀ l, vs = [.tpList l] → ow = some (.nat (tpsLenUNat l))
  | "tps.shift1", vs, ow => ∀ l, vs = [.tpList l] → ∃ r, ow = some (.tpList r) ∧ (TpsShift1 l r)
  -- ── Slice 02: Tm free vars, shifting, lowering, instantiation ───────────────────────────────
  | "tm.fv", vs, ow => ∀ m, vs = [.tm m] → ∃ r, ow = some (.nat r) ∧ (TmFv m r)
  | "tm.shift", vs, ow => ∀ c k m, vs = [.nat c, .nat k, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmShift c k m r)
  | "tm.shift.go", vs, ow => ∀ o c k m, vs = [.cmp o, .nat c, .nat k, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmShiftGo o c k m r)
  | "tm.shift.rec", vs, ow => ∀ c k m, vs = [.nat c, .nat k, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmShiftRec c k m r)
  | "tm.down", vs, ow => ∀ c m, vs = [.nat c, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmDown c m r)
  | "tm.inst", vs, ow => ∀ d n m, vs = [.nat d, .tm n, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmInst d n m r)
  | "tm.inst.go", vs, ow => ∀ o d n m, vs = [.cmp o, .nat d, .tm n, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmInstGo o d n m r)
  | "tm.inst.rec", vs, ow => ∀ d n m, vs = [.nat d, .tm n, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmInstRec d n m r)
  | "tm.tshift", vs, ow => ∀ c k m, vs = [.nat c, .nat k, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmTShift c k m r)
  | "tm.tshift.rec", vs, ow => ∀ c k m, vs = [.nat c, .nat k, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmTShiftRec c k m r)
  | "tm.tdown", vs, ow => ∀ c m, vs = [.nat c, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmTDown c m r)
  | "tm.tinst", vs, ow => ∀ d b m, vs = [.nat d, .tp b, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmTInst d b m r)
  | "tm.free", vs, ow => ∀ k m, vs = [.nat k, .tm m] → ∃ r, ow = some (.bool r) ∧ (TmFree k m r)
  -- ── Slice 03: tm.tfree, tm.closed, tm.prot, reachability guards, tm.tag, tm.eq ──────────────
  | "tm.tfree", vs, ow => ∀ k m, vs = [.nat k, .tm m] → ∃ r, ow = some (.bool r) ∧ (TmTFree k m r)
  | "tm.closed", vs, ow => ∀ k m, vs = [.nat k, .tm m] → ∃ r, ow = some (.bool r) ∧ (TmClosed k m r)
  | "tm.prot", vs, ow => ∀ m, vs = [.tm m] → ow = some (.bool (ofBool (tmProt m)))
  | "reach.bool", vs, ow => ∀ x, vs = [.reachRes x] → ∃ r, ow = some (.bool r) ∧ (IndexedReachabilityGuard.ReachBool x r)
  | "tm.reaches.ds", vs, ow => ∀ ds n m, vs = [.decls ds, .name n, .tm m] → ∃ r, ow = some (.bool r) ∧ (ChecksDS ds n m r)
  | "tm.reaches.ds.go", vs, ow => ∀ ds n seen m, vs = [.decls ds, .name n, .nameSet seen, .tm m] → ∃ r, ow = some (.reachRes r) ∧ (EvalDS ds n (.go seen m) r)
  | "tm.reaches.ds.bin", vs, ow => ∀ ds n r1 m2, vs = [.decls ds, .name n, .reachRes r1, .tm m2] → ∃ r, ow = some (.reachRes r) ∧ (EvalDS ds n (.bin r1 m2) r)
  | "tm.reaches.ds.nm", vs, ow => ∀ ds n seen m eq, vs = [.decls ds, .name n, .nameSet seen, .name m, .bool eq] → ∃ r, ow = some (.reachRes r) ∧ (EvalDS ds n (.named seen m eq) r)
  | "tm.reaches.ds.seen", vs, ow => ∀ ds n seen m vis, vs = [.decls ds, .name n, .nameSet seen, .name m, .bool vis] → ∃ r, ow = some (.reachRes r) ∧ (EvalDS ds n (.seen seen m vis) r)
  | "tm.reaches.ds.ent", vs, ow => ∀ ds n seen e, vs = [.decls ds, .name n, .nameSet seen, .termEntry e] → ∃ r, ow = some (.reachRes r) ∧ (EvalDS ds n (.entry seen e) r)
  | "tm.reaches.tt", vs, ow => ∀ tt n m, vs = [.termTrie tt, .name n, .tm m] → ∃ r, ow = some (.bool r) ∧ (IndexedReachabilityGuard.Checks tt n m r)
  | "tm.reaches.tt.go", vs, ow => ∀ tt n seen m, vs = [.termTrie tt, .name n, .nameSet seen, .tm m] → ∃ r, ow = some (.reachRes r) ∧ (IndexedReachabilityGuard.Eval tt n (.go seen m) r)
  | "tm.reaches.tt.bin", vs, ow => ∀ tt n r1 m2, vs = [.termTrie tt, .name n, .reachRes r1, .tm m2] → ∃ r, ow = some (.reachRes r) ∧ (IndexedReachabilityGuard.Eval tt n (.bin r1 m2) r)
  | "tm.reaches.tt.nm", vs, ow => ∀ tt n seen m eq, vs = [.termTrie tt, .name n, .nameSet seen, .name m, .bool eq] → ∃ r, ow = some (.reachRes r) ∧ (IndexedReachabilityGuard.Eval tt n (.named seen m eq) r)
  | "tm.reaches.tt.seen", vs, ow => ∀ tt n seen m vis, vs = [.termTrie tt, .name n, .nameSet seen, .name m, .bool vis] → ∃ r, ow = some (.reachRes r) ∧ (IndexedReachabilityGuard.Eval tt n (.seen seen m vis) r)
  | "tm.reaches.tt.ent", vs, ow => ∀ tt n seen e, vs = [.termTrie tt, .name n, .nameSet seen, .termEntry e] → ∃ r, ow = some (.reachRes r) ∧ (IndexedReachabilityGuard.Eval tt n (.entry seen e) r)
  | "tm.tag", vs, ow => ∀ m, vs = [.tm m] → ∃ r, ow = some (.nat r) ∧ (TmTag m r)
  | "tm.eq", vs, ow => ∀ a b, vs = [.tm a, .tm b] → ∃ r, ow = some (.bool r) ∧ (TmEq a b r)
  -- ── Slice 04: beta-eta normal form, delta, norm, normalize ──────────────────────────────────
  | "tm.nf", vs, ow => ∀ m, vs = [.tm m] → ∃ r, ow = some (.tm r) ∧ (TmNf m r)
  | "nf.app", vs, ow => ∀ f x, vs = [.tm f, .tm x] → ∃ r, ow = some (.tm r) ∧ (NfApp f x r)
  | "nf.lam", vs, ow => ∀ a b, vs = [.tp a, .tm b] → ∃ r, ow = some (.tm r) ∧ (NfLam a b r)
  | "nf.eta", vs, ow => ∀ a f x, vs = [.tp a, .tm f, .tm x] → ∃ r, ow = some (.tm r) ∧ (NfEta a f x r)
  | "nf.tapp", vs, ow => ∀ f a, vs = [.tm f, .tp a] → ∃ r, ow = some (.tm r) ∧ (NfTApp f a r)
  | "nf.tlam", vs, ow => ∀ b, vs = [.tm b] → ∃ r, ow = some (.tm r) ∧ (NfTLam b r)
  | "nf.teta", vs, ow => ∀ f a, vs = [.tm f, .tp a] → ∃ r, ow = some (.tm r) ∧ (NfTEta f a r)
  | "tm.delta", vs, ow => ∀ t m, vs = [.thy t, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmDeltaThy t m r)
  | "delta.named", vs, ow => ∀ t n e, vs = [.thy t, .name n, .termEntry e] → ∃ r, ow = some (.tm r) ∧ (DeltaNamedThy t n e r)
  | "tm.norm", vs, ow => ∀ t m, vs = [.thy t, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmNormThy t m r)
  | "tm.normalize", vs, ow => ∀ t m, vs = [.thy t, .tm m] → ∃ r, ow = some (.tm r) ∧ (tmProt m = true ∧ TmNormThy t m r)
  -- ── Slice 05: typing, conversion, TmList, proof checking, prims, list lookups ───────────────
  | "tm.infer", vs, ow => ∀ t d ts m, vs = [.thy t, .nat d, .tpList ts, .tm m] → ∃ r, ow = some (.tp r) ∧ (TmInferThy t d ts m r)
  | "infer.named", vs, ow => ∀ e, vs = [.termEntry e] → ∃ r, ow = some (.tp r) ∧ (InferNamed e r)
  | "tm.isprop", vs, ow => ∀ t d ts m, vs = [.thy t, .nat d, .tpList ts, .tm m] → ow = some (.yes ()) ∧ TmIsPropThy t d ts m
  | "tm.conv", vs, ow => ∀ t d ts m n, vs = [.thy t, .nat d, .tpList ts, .tm m, .tm n] → ∃ r, ow = some (.bool r) ∧ (TmConvThy t d ts m n r)
  | "conv.typed", vs, ow => ∀ t e m n, vs = [.thy t, .bool e, .tm m, .tm n] → ∃ r, ow = some (.bool r) ∧ (ConvTypedThy t e m n r)
  | "tms.nth", vs, ow => ∀ l i, vs = [.tmList l, .nat i] → ∃ r, ow = some (.tm r) ∧ (TmsNth l i r)
  | "tms.shift1", vs, ow => ∀ l, vs = [.tmList l] → ∃ r, ow = some (.tmList r) ∧ (TmsShift1 l r)
  | "tms.closed", vs, ow => ∀ k l, vs = [.nat k, .tmList l] → ow = some (.bool (ofBool (tmsClosedFn k l)))
  | "tms.prot", vs, ow => ∀ l, vs = [.tmList l] → ow = some (.bool (ofBool (tmsProtFn l)))
  | "tms.norm", vs, ow => ∀ t l, vs = [.thy t, .tmList l] → ∃ r, ow = some (.tmList r) ∧ (TmsNormThy t l r)
  | "tms.formed", vs, ow => ∀ t d ts l, vs = [.thy t, .nat d, .tpList ts, .tmList l] → ow = some (.yes ()) ∧ TmsFormedThy t d ts l
  | "pf.prot", vs, ow => ∀ e, vs = [.pf e] → ow = some (.bool (ofBool (pfProt e)))
  | "ctx.safe", vs, ow => ∀ c, vs = [.ctx c] → ow = some (.bool (ofBool (ctxSafeFn c)))
  | "pf.ref", vs, ow => ∀ t c e, vs = [.thy t, .ctx c, .pf e] → ∃ r, ow = some (.tm r) ∧ (PfRefThy t c e r)
  | "pf.check", vs, ow => ∀ t c e, vs = [.thy t, .ctx c, .pf e] → ∃ r, ow = some (.tm r) ∧ (PfCheckThy t c e r)
  | "pf.check.ref", vs, ow => ∀ t c e, vs = [.thy t, .ctx c, .pf e] → ∃ r, ow = some (.tm r) ∧ (PfCheckRefThy t c e r)
  | "thm.check", vs, ow => ∀ t p e, vs = [.thy t, .tm p, .pf e] → ow = some (.yes ()) ∧ ThmCheckThy t p e
  | "prims.nth", vs, ow => ∀ l i, vs = [.prims l, .nat i] → ∃ r, ow = some (.primEntry r) ∧ (PrimsNth l i r)
  | "thy.prim", vs, ow => ∀ t i, vs = [.thy t, .nat i] → ow = some (.primEntry (thyPrimFn t i))
  | "thy.term", vs, ow => ∀ t n, vs = [.thy t, .name n] → ow = some (.termEntry (thyTermFn t n))
  | "thy.known", vs, ow => ∀ t n, vs = [.thy t, .name n] → ow = some (.knownEntry (thyKnownFn t n))
  | "ds.term", vs, ow => ∀ l n, vs = [.decls l, .name n] → ∃ r, ow = some (.termEntry r) ∧ (DsTerm l n r)
  | "ds.known", vs, ow => ∀ l n, vs = [.decls l, .name n] → ow = some (.knownEntry (dsKnownFn l n))
  -- ── Slice 06: list freshness/admission, tries (tt/kt), NameSet, deps.union ──────────────────
  | "ds.has-term", vs, ow => ∀ l n, vs = [.decls l, .name n] → ow = some (.bool (ofBool (dsHasTermFn l n)))
  | "ds.has-known", vs, ow => ∀ l n, vs = [.decls l, .name n] → ow = some (.bool (ofBool (dsHasKnownFn l n)))
  | "thy.fresh-term", vs, ow => ∀ t n, vs = [.thy t, .name n] → ow = some (.bool (ofBool (thyFreshTermFn t n)))
  | "thy.fresh-known", vs, ow => ∀ t n, vs = [.thy t, .name n] → ow = some (.bool (ofBool (thyFreshKnownFn t n)))
  | "ss.param", vs, ow => ∀ l n, vs = [.sels l, .name n] → ow = some (.selEntry (ssParamFn l n))
  | "ss.known", vs, ow => ∀ l n, vs = [.sels l, .name n] → ow = some (.selEntry (ssKnownFn l n))
  | "thy.select-param", vs, ow => ∀ t n a, vs = [.thy t, .name n, .tp a] → ∃ r, ow = some (.thy r) ∧ (SelectParamStep t n a r)
  | "thy.select-known", vs, ow => ∀ t n p, vs = [.thy t, .name n, .tm p] → ∃ r, ow = some (.thy r) ∧ (SelectKnownStep t n p r)
  | "thy.admit-param", vs, ow => ∀ t n a, vs = [.thy t, .name n, .tp a] → ∃ r, ow = some (.thy r) ∧ (AdmitParamStep t n a r)
  | "thy.admit-def", vs, ow => ∀ t n a b, vs = [.thy t, .name n, .tp a, .tm b] → ∃ r, ow = some (.thy r) ∧ (AdmitDefStep t n a b r)
  | "thy.admit-axiom", vs, ow => ∀ t n p, vs = [.thy t, .name n, .tm p] → ∃ r, ow = some (.thy r) ∧ (AdmitAxiomStep t n p r)
  | "thy.admit-hole", vs, ow => ∀ t n p, vs = [.thy t, .name n, .tm p] → ∃ r, ow = some (.thy r) ∧ (AdmitHoleStep t n p r)
  | "thy.admit-thm", vs, ow => ∀ t n p e, vs = [.thy t, .name n, .tm p, .pf e] → ∃ r, ow = some (.thy r) ∧ (AdmitThmStep t n p e r)
  | "thy.conjecture", vs, ow => ∀ t p, vs = [.thy t, .tm p] → ow = some (.yes ()) ∧ ThyConjectureOk t p
  | "tt.get", vs, ow => ∀ tt n, vs = [.termTrie tt, .name n] → ∃ r, ow = some (.termEntry r) ∧ (TtGet tt n r)
  | "tt.entry-ranked", vs, ow => ∀ e rk, vs = [.termEntry e, .nat rk] → ∃ r, ow = some (.termRanked r) ∧ (TtEntryRanked e rk r)
  | "tt.get-ranked", vs, ow => ∀ tt n, vs = [.termTrie tt, .name n] → ∃ r, ow = some (.termRanked r) ∧ (TtGetRanked tt n r)
  | "tt.put", vs, ow => ∀ tt n e rk, vs = [.termTrie tt, .name n, .termEntry e, .nat rk] → ow = some (.termTrie (ttPutFn tt n e rk))
  | "kt.get", vs, ow => ∀ kt n, vs = [.knownTrie kt, .name n] → ow = some (.knownEntry (ktGetEntryFn kt n))
  | "kt.entry-meta", vs, ow => ∀ e auth d, vs = [.knownEntry e, .knownAuth auth, .deps d] → ow = some (.knownMeta (ktEntryMetaFn e auth d))
  | "kt.get-meta", vs, ow => ∀ kt n, vs = [.knownTrie kt, .name n] → ow = some (.knownMeta (ktGetMetaFn kt n))
  | "kt.put", vs, ow => ∀ kt n e auth d, vs = [.knownTrie kt, .name n, .knownEntry e, .knownAuth auth, .deps d] → ow = some (.knownTrie (ktPutMetaFn kt n e auth d))
  | "ns.eq", vs, ow => ∀ a b, vs = [.nameSet a, .nameSet b] → ∃ r, ow = some (.bool r) ∧ (NsEq a b r)
  | "ns.has", vs, ow => ∀ s n, vs = [.nameSet s, .name n] → ∃ r, ow = some (.bool r) ∧ (IndexedReachabilityGuard.Has s n r)
  | "ns.single", vs, ow => ∀ n, vs = [.name n] → ∃ r, ow = some (.nameSet r) ∧ (IndexedReachabilityGuard.Single n r)
  | "ns.union", vs, ow => ∀ a b, vs = [.nameSet a, .nameSet b] → ∃ r, ow = some (.nameSet r) ∧ (IndexedReachabilityGuard.Union a b r)
  | "ns.union.ne", vs, ow => ∀ same a b, vs = [.bool same, .nameSet a, .nameSet b] → ∃ r, ow = some (.nameSet r) ∧ (NsEq a b same → IndexedReachabilityGuard.Union a b r)
  | "deps.union", vs, ow => ∀ a b, vs = [.deps a, .deps b] → ow = some (.deps (depsUnionFn a b))
  -- ── Slice 07: pf.deps, deps/ns/km resolve, st, te/ke.has, env delta/infer, spines, whnf ─────
  | "pf.deps", vs, ow => ∀ kt e, vs = [.knownTrie kt, .pf e] → ∃ r, ow = some (.deps r) ∧ (PfDeps kt e r)
  | "ns.resolve", vs, ow => ∀ root cur hs, vs = [.knownTrie root, .knownTrie cur, .nameSet hs] → ∃ r, ow = some (.deps r) ∧ (NsResolve root cur hs r)
  | "ns.resolve.here", vs, ow => ∀ root b e auth d, vs = [.knownTrie root, .bool b, .knownEntry e, .knownAuth auth, .deps d] → ∃ r, ow = some (.deps r) ∧ (NsResolveHere root b e auth d r)
  | "deps.resolve", vs, ow => ∀ kt d, vs = [.knownTrie kt, .deps d] → ∃ r, ow = some (.deps r) ∧ (DepsResolve kt d r)
  | "km.resolve", vs, ow => ∀ kt m, vs = [.knownTrie kt, .knownMeta m] → ∃ r, ow = some (.knownMeta r) ∧ (KmResolve kt m r)
  | "st.get", vs, ow => ∀ st n, vs = [.selTrie st, .name n] → ow = some (.selEntry (stGetFn st n))
  | "st.put", vs, ow => ∀ st n e, vs = [.selTrie st, .name n, .selEntry e] → ow = some (.selTrie (stPutFn st n e))
  | "te.has", vs, ow => ∀ e, vs = [.termEntry e] → ow = some (.bool (ofBool (teHasFn e)))
  | "ke.has", vs, ow => ∀ e, vs = [.knownEntry e] → ow = some (.bool (ofBool (keHasFn e)))
  | "tm.delta.tt", vs, ow => ∀ tt m, vs = [.termTrie tt, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmDeltaTT tt m r)
  | "delta.tt.named", vs, ow => ∀ tt n e, vs = [.termTrie tt, .name n, .termEntry e] → ∃ r, ow = some (.tm r) ∧ (DeltaTTNamed tt n e r)
  | "tm.norm.tt", vs, ow => ∀ tt m, vs = [.termTrie tt, .tm m] → ∃ r, ow = some (.tm r) ∧ (TmNormTT tt m r)
  | "tm.infer.env", vs, ow => ∀ te d ts m, vs = [.termEnv te, .nat d, .tpList ts, .tm m] → ∃ r, ow = some (.tp r) ∧ (TmInferEnv te d ts m r)
  | "tm.isprop.env", vs, ow => ∀ te d ts m, vs = [.termEnv te, .nat d, .tpList ts, .tm m] → ow = some (.yes ()) ∧ TmIsPropEnv te d ts m
  | "tms.formed.env", vs, ow => ∀ te d ts l, vs = [.termEnv te, .nat d, .tpList ts, .tmList l] → ow = some (.yes ()) ∧ TmsFormedEnv te d ts l
  | "spa.eq", vs, ow => ∀ a b, vs = [.spArg a, .spArg b] → ∃ r, ow = some (.bool r) ∧ (SpaEq a b r)
  | "sp.eq", vs, ow => ∀ a b, vs = [.spine a, .spine b] → ∃ r, ow = some (.bool r) ∧ (SpEq a b r)
  | "whnf.peel", vs, ow => ∀ m sp, vs = [.tm m, .spine sp] → ∃ r, ow = some (.whnf r) ∧ (WhnfPeel m sp r)
  | "tm.whnf", vs, ow => ∀ m, vs = [.tm m] → ∃ r, ow = some (.whnf r) ∧ (TmWhnf m r)
  | "sp.rebuild", vs, ow => ∀ h sp, vs = [.tm h, .spine sp] → ∃ r, ow = some (.tm r) ∧ (SpRebuild h sp r)
  -- ── Slice 08: wh.class, tm.def-info, conv.lazy, conv.cls, conv.unfold, conv.neu.same ────────
  | "wh.class", vs, ow => ∀ w, vs = [.whnf w] → ∃ r, ow = some (.whClass r) ∧ (WhClassOf w r)
  | "tm.def-info", vs, ow => ∀ tt h, vs = [.termTrie tt, .tm h] → ∃ r, ow = some (.termRanked r) ∧ (TmDefInfo tt h r)
  | "conv.lazy", vs, ow => ∀ tt a b, vs = [.termTrie tt, .tm a, .tm b] → ∃ r, ow = some (.bool r) ∧ (ConvLazy tt a b r)
  | "conv.lazy.ne", vs, ow => ∀ tt e a b, vs = [.termTrie tt, .bool e, .tm a, .tm b] → ∃ r, ow = some (.bool r) ∧ (ConvLazyNe tt e a b r)
  | "conv.guard", vs, ow => ∀ tt ok a b, vs = [.termTrie tt, .bool ok, .tm a, .tm b] → ∃ r, ow = some (.bool r) ∧ (ConvGuard tt ok a b r)
  | "conv.cls", vs, ow => ∀ tt ca cb, vs = [.termTrie tt, .whClass ca, .whClass cb] → ∃ r, ow = some (.bool r) ∧ (ConvCls tt ca cb r)
  | "conv.unfold.r", vs, ow => ∀ tt ca hb sb, vs = [.termTrie tt, .whClass ca, .tm hb, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvUnfoldR tt ca hb sb r)
  | "conv.unfold.r.info", vs, ow => ∀ tt ca sb info, vs = [.termTrie tt, .whClass ca, .spine sb, .termRanked info] → ∃ r, ow = some (.bool r) ∧ (ConvUnfoldRInfo tt ca sb info r)
  | "conv.unfold.l", vs, ow => ∀ tt ha sa cb, vs = [.termTrie tt, .tm ha, .spine sa, .whClass cb] → ∃ r, ow = some (.bool r) ∧ (ConvUnfoldL tt ha sa cb r)
  | "conv.unfold.l.info", vs, ow => ∀ tt sa info cb, vs = [.termTrie tt, .spine sa, .termRanked info, .whClass cb] → ∃ r, ow = some (.bool r) ∧ (ConvUnfoldLInfo tt sa info cb r)
  | "conv.neu", vs, ow => ∀ tt ha sa hb sb, vs = [.termTrie tt, .tm ha, .spine sa, .tm hb, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvNeu tt ha sa hb sb r)
  | "conv.neu.eq", vs, ow => ∀ tt same ha sa hb sb, vs = [.termTrie tt, .bool same, .tm ha, .spine sa, .tm hb, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvNeuEq tt same ha sa hb sb r)
  | "conv.neu.same", vs, ow => ∀ tt ok ha sa sb, vs = [.termTrie tt, .bool ok, .tm ha, .spine sa, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvNeuSame tt ok ha sa sb r)
  | "conv.neu.same.info", vs, ow => ∀ tt sa sb info, vs = [.termTrie tt, .spine sa, .spine sb, .termRanked info] → ∃ r, ow = some (.bool r) ∧ (ConvNeuSameInfo tt sa sb info r)
  -- ── Slice 09: conv.neu.diff/pick, conv.sp, whnf.head, pf.lazy, indexed theory ops ───────────
  | "conv.neu.diff", vs, ow => ∀ tt ha sa ia hb sb ib, vs = [.termTrie tt, .tm ha, .spine sa, .termRanked ia, .tm hb, .spine sb, .termRanked ib] → ∃ r, ow = some (.bool r) ∧ (ConvNeuDiff tt ha sa ia hb sb ib r)
  | "conv.neu.pick", vs, ow => ∀ tt ord ha sa ba hb sb bb, vs = [.termTrie tt, .cmp ord, .tm ha, .spine sa, .tm ba, .tm hb, .spine sb, .tm bb] → ∃ r, ow = some (.bool r) ∧ (ConvNeuPick tt ord ha sa ba hb sb bb r)
  | "conv.sp", vs, ow => ∀ tt sa sb, vs = [.termTrie tt, .spine sa, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvSp tt sa sb r)
  | "conv.sp.ne", vs, ow => ∀ tt same sa sb, vs = [.termTrie tt, .bool same, .spine sa, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvSpNe tt same sa sb r)
  | "conv.sp.guard", vs, ow => ∀ tt ok sa sb, vs = [.termTrie tt, .bool ok, .spine sa, .spine sb] → ∃ r, ow = some (.bool r) ∧ (ConvSpGuard tt ok sa sb r)
  | "whnf.head", vs, ow => ∀ tt m, vs = [.termTrie tt, .tm m] → ∃ r, ow = some (.whClass r) ∧ (WhnfHead tt m r)
  | "whnf.head.cls", vs, ow => ∀ tt c, vs = [.termTrie tt, .whClass c] → ∃ r, ow = some (.whClass r) ∧ (WhnfHeadCls tt c r)
  | "whnf.head.neu", vs, ow => ∀ tt h sp info, vs = [.termTrie tt, .tm h, .spine sp, .termRanked info] → ∃ r, ow = some (.whClass r) ∧ (WhnfHeadNeu tt h sp info r)
  | "pf.lazy", vs, ow => ∀ t c e, vs = [.thy t, .ctx c, .pf e] → ∃ r, ow = some (.tm r) ∧ (PfLazyThy t c e r)
  | "pf.check.lazy", vs, ow => ∀ t c e, vs = [.thy t, .ctx c, .pf e] → ∃ r, ow = some (.tm r) ∧ (PfCheckLazyThy t c e r)
  | "thm.check.lazy", vs, ow => ∀ t p e, vs = [.thy t, .tm p, .pf e] → ow = some (.yes ()) ∧ ThmCheckLazyThy t p e
  | "thy.fill-hole", vs, ow => ∀ t n e, vs = [.thy t, .name n, .pf e] → ∃ r, ow = some (.thy r) ∧ (FillHoleStep t n e r)
  | "thy.check-thm-deps", vs, ow => ∀ t p e, vs = [.thy t, .tm p, .pf e] → ∃ r, ow = some (.deps r) ∧ (CheckThmDepsOk t p e r)
  | "thy.known-meta", vs, ow => ∀ t n, vs = [.thy t, .name n] → ∃ r, ow = some (.knownMeta r) ∧ (ThyKnownMetaOk t n r)
  | _, _, _ => False

#print axioms mgRows_eq_extract
#print axioms mgRows_length
#print axioms mg_allWellFormed

end Mettapedia.Languages.Megalodon.RuleModuleSourceDefs
