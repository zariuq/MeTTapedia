module

public import Mettapedia.Machines.CertifiedMemo

public import Mettapedia.Tools.Formats.Lean.ArenaNDJSON
public import Mettapedia.Languages.Lean.Spec.Expr

/-!
# Independent lean4export 3.1.0 NDJSON reader for the `proj` extension (`Spec.Expr`)

Additive companion to `ArenaNDJSON` leaving `ArenaNDJSON.lean` untouched. Reuses `ArenaNDJSON`'s
strict RFC-8259 JSON parser, name/level tables, and `ArenaInductBlock` representation, extending
expression decoding to `.proj typeName idx struct`, `.letE` (with sharing-preserving zeta
expansion, O(N) pre-allocation size guards, and syntactic `ProjLetObligation` extraction), and
mode-parameterized `.lit` (`.natVal` and `.strVal` in `.compact` mode) into `Spec.Expr`
(declining `quot` mismatches, unsafe/mutual defs).

This module imports no derivation search, proof compiler, or MM0 renderer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON

open Lean4Lean
open Mettapedia.Languages.Lean
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON

/-! ## Decidable closedness, universe-scope, and constructor predicates on `Spec.Expr` -/

def specClosedN (d : Nat) : Spec.Expr → Bool
  | .bvar i => decide (i < d)
  | .sort _ | .const _ _ | .lit _ => true
  | .app f a => specClosedN d f && specClosedN d a
  | .lam A b | .forallE A b => specClosedN d A && specClosedN (d + 1) b
  | .letE A v b => specClosedN d A && specClosedN d v && specClosedN (d + 1) b
  | .proj _ _ s => specClosedN d s

theorem specClosedN_iff (d : Nat) (e : Spec.Expr) : specClosedN d e = true ↔ e.ClosedN d := by
  induction e generalizing d with
  | bvar i => simp [specClosedN, Spec.Expr.ClosedN]
  | sort _ | const _ _ | lit _ => simp [specClosedN, Spec.Expr.ClosedN]
  | app f a ihf iha => simp [specClosedN, Spec.Expr.ClosedN, ihf d, iha d]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [specClosedN, Spec.Expr.ClosedN, ihA d, ihb (d + 1)]
  | letE A v b ihA ihv ihb =>
      simp [specClosedN, Spec.Expr.ClosedN, ihA d, ihv d, ihb (d + 1), and_assoc]
  | proj _ _ s ihs => simp [specClosedN, Spec.Expr.ClosedN, ihs d]

def specLevelWF (U : Nat) : Spec.Expr → Bool
  | .bvar _ | .lit _ => true
  | .sort l => levelWF U l
  | .const _ ls => ls.all (levelWF U)
  | .app f a => specLevelWF U f && specLevelWF U a
  | .lam A b | .forallE A b => specLevelWF U A && specLevelWF U b
  | .letE A v b => specLevelWF U A && specLevelWF U v && specLevelWF U b
  | .proj _ _ s => specLevelWF U s

theorem specLevelWF_iff (U : Nat) (e : Spec.Expr) : specLevelWF U e = true ↔ e.LevelWF U := by
  induction e with
  | bvar _ | lit _ => simp [specLevelWF, Spec.Expr.LevelWF]
  | sort l => simp [specLevelWF, Spec.Expr.LevelWF, levelWF_iff]
  | const _ ls => simp [specLevelWF, Spec.Expr.LevelWF, levelWF_iff]
  | app f a ihf iha => simp [specLevelWF, Spec.Expr.LevelWF, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [specLevelWF, Spec.Expr.LevelWF, ihA, ihb]
  | letE A v b ihA ihv ihb => simp [specLevelWF, Spec.Expr.LevelWF, ihA, ihv, ihb, and_assoc]
  | proj _ _ s ihs => simp [specLevelWF, Spec.Expr.LevelWF, ihs]

def specHasProj : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => false
  | .app f a | .lam f a | .forallE f a => specHasProj f || specHasProj a
  | .letE A v b => specHasProj A || specHasProj v || specHasProj b
  | .proj _ _ _ => true

def specNoLetLit : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .app f a | .lam f a | .forallE f a => specNoLetLit f && specNoLetLit a
  | .proj _ _ s => specNoLetLit s
  | .letE _ _ _ | .lit _ => false

def specNoLit : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .app f a | .lam f a | .forallE f a => specNoLit f && specNoLit a
  | .letE A v b => specNoLit A && specNoLit v && specNoLit b
  | .proj _ _ s => specNoLit s
  | .lit _ => false

/-- True iff `e` contains no `.letE` and no `.lit (.strVal _)` (allows arbitrary `.lit (.natVal n)`). -/
def specNoLetNoStr : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit (.natVal _) => true
  | .app f a | .lam f a | .forallE f a => specNoLetNoStr f && specNoLetNoStr a
  | .proj _ _ s => specNoLetNoStr s
  | .letE _ _ _ | .lit (.strVal _) => false

/-- True iff `e` contains no `.lit (.strVal _)` (allows `.letE`, `.proj`, and arbitrary `.lit (.natVal n)`). -/
def specNoStr : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit (.natVal _) => true
  | .app f a | .lam f a | .forallE f a => specNoStr f && specNoStr a
  | .letE A v b => specNoStr A && specNoStr v && specNoStr b
  | .proj _ _ s => specNoStr s
  | .lit (.strVal _) => false

/-- True iff `e` contains no `.letE` (allows `.proj`, `.lit (.natVal _)`, and `.lit (.strVal _)`). -/
def specNoLet : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit _ => true
  | .app f a | .lam f a | .forallE f a => specNoLet f && specNoLet a
  | .proj _ _ s => specNoLet s
  | .letE _ _ _ => false

/-- True iff `e` contains no `.lit (.natVal _)` (allows `.letE`, `.proj`, and `.lit (.strVal _)`). -/
def specNoNatLit : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ | .lit (.strVal _) => true
  | .app f a | .lam f a | .forallE f a => specNoNatLit f && specNoNatLit a
  | .letE A v b => specNoNatLit A && specNoNatLit v && specNoNatLit b
  | .proj _ _ s => specNoNatLit s
  | .lit (.natVal _) => false

theorem specNoStr_of_noLetNoStr : ∀ {e : Spec.Expr}, specNoLetNoStr e = true → specNoStr e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit (.natVal _), _ => rfl
  | .app f a, h => by
      simp only [specNoLetNoStr, Bool.and_eq_true] at h
      simp [specNoStr, specNoStr_of_noLetNoStr h.1, specNoStr_of_noLetNoStr h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNoLetNoStr, Bool.and_eq_true] at h
      simp [specNoStr, specNoStr_of_noLetNoStr h.1, specNoStr_of_noLetNoStr h.2]
  | .proj _ _ s, h => specNoStr_of_noLetNoStr (e := s) h
  | .letE _ _ _, h => by cases h
  | .lit (.strVal _), h => by cases h

theorem specNoLetNoStr_liftN (e : Spec.Expr) (n k : Nat) :
    specNoLetNoStr (e.liftN n k) = specNoLetNoStr e := by
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha => simp [Spec.Expr.liftN, specNoLetNoStr, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [Spec.Expr.liftN, specNoLetNoStr, ihA, ihb]
  | letE _ _ _ => rfl
  | proj _ _ s ihs => simp [Spec.Expr.liftN, specNoLetNoStr, ihs]

theorem specNoLet_liftN (e : Spec.Expr) (n k : Nat) :
    specNoLet (e.liftN n k) = specNoLet e := by
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha => simp [Spec.Expr.liftN, specNoLet, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [Spec.Expr.liftN, specNoLet, ihA, ihb]
  | letE _ _ _ => rfl
  | proj _ _ s ihs => simp [Spec.Expr.liftN, specNoLet, ihs]

/-- Input decimal digit cap on raw `natVal` strings in compact mode before allocating `Nat`. -/
def maxNatLitInputDigits : Nat := 10000

/-- Default Unicode scalar code-point length cap on raw `strVal` strings in compact string mode
(`0` = unlimited). -/
def maxStrLitLen : Nat := 4096

def allAsciiDigits : List Char → Bool
  | [] => true
  | c :: cs => ('0' ≤ c && c ≤ '9') && allAsciiDigits cs

def parseNatValUnboundedAux (rem : Nat) : List Char → Nat → Option (Option Nat)
  | [], acc => some (some acc)
  | c :: cs, acc =>
      if '0' ≤ c && c ≤ '9' then
        match rem with
        | 0 => if allAsciiDigits cs then some none else none
        | r + 1 => parseNatValUnboundedAux r cs (acc * 10 + (c.toNat - '0'.toNat))
      else none

/-- Parse an arbitrary-precision decimal `natVal` string up to `maxDigits` digits:
`none` = malformed (`REJECT`), `some none` = exceeds `maxDigits` (`DECLINE`), `some (some n)` = exact `n`. -/
def parseNatValUnbounded (maxDigits : Nat) (s : String) : Option (Option Nat) :=
  match s.toList with
  | [] => none
  | cs => parseNatValUnboundedAux maxDigits cs 0

/-- Literal handling mode shared by the unified reader, encoder, statement builder, and soundness theorem:
- `.unary bound`: expand `Nat` literals `≤ bound` (default 64) to unary `Nat.succ^n Nat.zero` (`proj.mm0`);
- `.compactNat maxDigits`: keep arbitrary `Nat` literals verbatim as `.lit (.natVal n)` up to `maxDigits`
  decimal digits (`natlit.mm0`);
- `.compact maxDigits maxStrLen`: keep arbitrary `Nat` literals AND compact Unicode scalar `String`
  literals verbatim as `.lit (.strVal s)` up to `maxStrLen` characters (`strlit.mm0`, importing `conj.mm0`). -/
inductive LitMode where
  | unary (bound : Nat := natLitUnaryBound)
  | compactNat (maxDigits : Nat := maxNatLitInputDigits)
  | compact (maxDigits : Nat := maxNatLitInputDigits) (maxStrLen : Nat := maxStrLitLen)
  deriving DecidableEq, Repr, Inhabited

namespace LitMode

/-- Whether `Nat` literals are encoded compactly as `(natLit (encodeBnum n))` (`natlit.mm0` / `strlit.mm0`). -/
def allowsCompactNat : LitMode → Bool
  | .unary _ => false
  | .compactNat _ => true
  | .compact _ _ => true

/-- Whether `String` literals are encoded compactly as `(strLit (encodeCPList s.toList))` (`strlit.mm0`). -/
def allowsCompactStr : LitMode → Bool
  | .unary _ => false
  | .compactNat _ => false
  | .compact _ _ => true

/-- Whether the target MM0 base imports `conj.mm0` (`wconj`/`wfst`/`wsnd` world-hypothesis bundling). -/
def supportsWConj : LitMode → Bool
  | .unary _ => false
  | .compactNat _ => false
  | .compact _ _ => true

def allowsLit : LitMode → Spec.Expr → Bool
  | .unary _ => specNoLit
  | .compactNat _ => specNoStr
  | .compact _ _ => fun _ => true

def targetOk : LitMode → Spec.Expr → Bool
  | .unary _ => specNoLetLit
  | .compactNat _ => specNoLetNoStr
  | .compact _ _ => specNoLet

end LitMode

theorem specNoLit_of_noLetLit : ∀ {e : Spec.Expr}, specNoLetLit e = true → specNoLit e = true
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .app f a, h => by
      simp only [specNoLetLit, Bool.and_eq_true] at h
      simp [specNoLit, specNoLit_of_noLetLit h.1, specNoLit_of_noLetLit h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNoLetLit, Bool.and_eq_true] at h
      simp [specNoLit, specNoLit_of_noLetLit h.1, specNoLit_of_noLetLit h.2]
  | .proj _ _ s, h => specNoLit_of_noLetLit (e := s) h
  | .letE _ _ _, h => by cases h
  | .lit _, h => by cases h

theorem specNoLetLit_liftN (e : Spec.Expr) (n k : Nat) :
    specNoLetLit (e.liftN n k) = specNoLetLit e := by
  induction e generalizing k with
  | bvar _ | sort _ | const _ _ | lit _ => rfl
  | app f a ihf iha => simp [Spec.Expr.liftN, specNoLetLit, ihf, iha]
  | lam A b ihA ihb | forallE A b ihA ihb => simp [Spec.Expr.liftN, specNoLetLit, ihA, ihb]
  | letE _ _ _ => rfl
  | proj _ _ s ihs => simp [Spec.Expr.liftN, specNoLetLit, ihs]

theorem LitMode.allowsLit_of_targetOk (mode : LitMode) {e : Spec.Expr}
    (h : mode.targetOk e = true) : mode.allowsLit e = true := by
  cases mode with
  | unary _ => exact specNoLit_of_noLetLit h
  | compactNat _ => exact specNoStr_of_noLetNoStr h
  | compact _ _ => rfl

theorem LitMode.targetOk_liftN (mode : LitMode) (e : Spec.Expr) (n k : Nat) :
    mode.targetOk (e.liftN n k) = mode.targetOk e := by
  cases mode with
  | unary _ => exact specNoLetLit_liftN e n k
  | compactNat _ => exact specNoLetNoStr_liftN e n k
  | compact _ _ => exact specNoLet_liftN e n k

theorem LitMode.allowsLit_app (mode : LitMode) (f a : Spec.Expr) :
    mode.allowsLit (.app f a) = (mode.allowsLit f && mode.allowsLit a) := by
  cases mode <;> rfl
theorem LitMode.allowsLit_lam (mode : LitMode) (A b : Spec.Expr) :
    mode.allowsLit (.lam A b) = (mode.allowsLit A && mode.allowsLit b) := by
  cases mode <;> rfl
theorem LitMode.allowsLit_forallE (mode : LitMode) (A b : Spec.Expr) :
    mode.allowsLit (.forallE A b) = (mode.allowsLit A && mode.allowsLit b) := by
  cases mode <;> rfl
theorem LitMode.allowsLit_letE (mode : LitMode) (A v b : Spec.Expr) :
    mode.allowsLit (.letE A v b) = (mode.allowsLit A && mode.allowsLit v && mode.allowsLit b) := by
  cases mode <;> rfl
theorem LitMode.allowsLit_proj (mode : LitMode) (tn : Lean.Name) (i : Nat) (s : Spec.Expr) :
    mode.allowsLit (.proj tn i s) = mode.allowsLit s := by
  cases mode <;> rfl

theorem LitMode.targetOk_app (mode : LitMode) (f a : Spec.Expr) :
    mode.targetOk (.app f a) = (mode.targetOk f && mode.targetOk a) := by
  cases mode <;> rfl
theorem LitMode.targetOk_lam (mode : LitMode) (A b : Spec.Expr) :
    mode.targetOk (.lam A b) = (mode.targetOk A && mode.targetOk b) := by
  cases mode <;> rfl
theorem LitMode.targetOk_forallE (mode : LitMode) (A b : Spec.Expr) :
    mode.targetOk (.forallE A b) = (mode.targetOk A && mode.targetOk b) := by
  cases mode <;> rfl
theorem LitMode.targetOk_proj (mode : LitMode) (tn : Lean.Name) (i : Nat) (s : Spec.Expr) :
    mode.targetOk (.proj tn i s) = mode.targetOk s := by
  cases mode <;> rfl

/-! ## Sharing-preserving zeta-expansion and `let` obligations on `Spec.Expr` -/

/-- Well-scopedness of a de Bruijn `Spec.Expr` binder context `Γ` (head is innermost binder). -/
def SpecCtxClosed : List Spec.Expr → Prop
  | [] => True
  | A :: Γ => A.ClosedN Γ.length ∧ SpecCtxClosed Γ

/-- Universe-parameter well-formedness of a `Spec.Expr` binder context `Γ`. -/
def SpecCtxLevelWF (U : Nat) : List Spec.Expr → Prop
  | [] => True
  | A :: Γ => A.LevelWF U ∧ SpecCtxLevelWF U Γ

/-- Target-predicate satisfaction across every binder type in `Γ` for `mode`. -/
def SpecCtxTargetOk (mode : LitMode) : List Spec.Expr → Prop
  | [] => True
  | A :: Γ => mode.targetOk A = true ∧ SpecCtxTargetOk mode Γ

/-- Absence of `letE` and `lit` across every binder type in `Γ` (unary instance). -/
abbrev SpecCtxNoLetLit : List Spec.Expr → Prop :=
  SpecCtxTargetOk (.unary natLitUnaryBound)

/-- Scope entry for surface-to-core zeta translation on `Spec.Expr`:
- `.vlam ty`: a `lam`/`forallE` binder extending the target de Bruijn context by `ty`;
- `.vlet ty val`: a `letE` binding sharing the already-expanded `val` by reference. -/
inductive SpecZetaEntry where
  | vlam (ty : Spec.Expr)
  | vlet (ty val : Spec.Expr)

abbrev SpecZetaCtx := List SpecZetaEntry

namespace SpecZetaCtx

def toCtx : SpecZetaCtx → List Spec.Expr
  | [] => []
  | .vlam A :: Δ => A :: toCtx Δ
  | .vlet _ _ :: Δ => toCtx Δ

end SpecZetaCtx

def SpecZetaCtxClosed : SpecZetaCtx → Prop
  | [] => True
  | .vlam A :: Δ => A.ClosedN (SpecZetaCtx.toCtx Δ).length ∧ SpecZetaCtxClosed Δ
  | .vlet A v :: Δ =>
      A.ClosedN (SpecZetaCtx.toCtx Δ).length ∧
      v.ClosedN (SpecZetaCtx.toCtx Δ).length ∧
      SpecZetaCtxClosed Δ

theorem SpecZetaCtxClosed.toCtxClosed : ∀ {Δ : SpecZetaCtx},
    SpecZetaCtxClosed Δ → SpecCtxClosed (SpecZetaCtx.toCtx Δ)
  | [], _ => trivial
  | .vlam _ :: _, ⟨hA, hΔ⟩ => ⟨hA, hΔ.toCtxClosed⟩
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩ => hΔ.toCtxClosed

def SpecZetaCtxLevelWF (U : Nat) : SpecZetaCtx → Prop
  | [] => True
  | .vlam A :: Δ => A.LevelWF U ∧ SpecZetaCtxLevelWF U Δ
  | .vlet A v :: Δ => A.LevelWF U ∧ v.LevelWF U ∧ SpecZetaCtxLevelWF U Δ

theorem SpecZetaCtxLevelWF.toCtxLevelWF {U : Nat} : ∀ {Δ : SpecZetaCtx},
    SpecZetaCtxLevelWF U Δ → SpecCtxLevelWF U (SpecZetaCtx.toCtx Δ)
  | [], _ => trivial
  | .vlam _ :: _, ⟨hA, hΔ⟩ => ⟨hA, hΔ.toCtxLevelWF⟩
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩ => hΔ.toCtxLevelWF

def SpecZetaCtxTargetOk (mode : LitMode) : SpecZetaCtx → Prop
  | [] => True
  | .vlam A :: Δ => mode.targetOk A = true ∧ SpecZetaCtxTargetOk mode Δ
  | .vlet A v :: Δ => mode.targetOk A = true ∧ mode.targetOk v = true ∧ SpecZetaCtxTargetOk mode Δ

abbrev SpecZetaCtxNoLetLit : SpecZetaCtx → Prop :=
  SpecZetaCtxTargetOk (.unary natLitUnaryBound)

theorem SpecZetaCtxTargetOk.toCtxTargetOk {mode : LitMode} : ∀ {Δ : SpecZetaCtx},
    SpecZetaCtxTargetOk mode Δ → SpecCtxTargetOk mode (SpecZetaCtx.toCtx Δ)
  | [], _ => trivial
  | .vlam _ :: _, ⟨hA, hΔ⟩ => ⟨hA, hΔ.toCtxTargetOk⟩
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩ => hΔ.toCtxTargetOk

abbrev SpecZetaCtxNoLetLit.toCtxNoLetLit {Δ : SpecZetaCtx}
    (h : SpecZetaCtxNoLetLit Δ) : SpecCtxNoLetLit (SpecZetaCtx.toCtx Δ) :=
  SpecZetaCtxTargetOk.toCtxTargetOk h

/-- Sharing-preserving lookup of surface de Bruijn index `i` in `Δ`:
returns the shared `Spec.Expr` directly when `depth == 0`, lifting by `depth` only across
enclosing `lam`/`forallE` binders. -/
def lookupSpecZeta : SpecZetaCtx → Nat → Nat → Spec.Expr
  | [], depth, i => .bvar (depth + i)
  | .vlam _ :: _, depth, 0 => .bvar depth
  | .vlam _ :: rest, depth, i + 1 => lookupSpecZeta rest (depth + 1) i
  | .vlet _ v :: _, depth, 0 => if depth == 0 then v else v.liftN depth 0
  | .vlet _ _ :: rest, depth, i + 1 => lookupSpecZeta rest depth i

theorem lookupSpecZeta_closedN : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxClosed Δ) {depth i : Nat},
    i < Δ.length → (lookupSpecZeta Δ depth i).ClosedN (depth + (SpecZetaCtx.toCtx Δ).length)
  | [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .vlam _ :: Δ, _, depth, 0, _ => by
      simp only [lookupSpecZeta, SpecZetaCtx.toCtx, List.length_cons, Spec.Expr.ClosedN]; omega
  | .vlam _ :: Δ, ⟨_, hΔ⟩, depth, i + 1, hi => by
      have ih := lookupSpecZeta_closedN hΔ (depth := depth + 1) (i := i) (Nat.lt_of_succ_lt_succ hi)
      simpa [lookupSpecZeta, SpecZetaCtx.toCtx, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih
  | .vlet _ v :: Δ, ⟨_, hv, _⟩, depth, 0, _ => by
      simp only [lookupSpecZeta, SpecZetaCtx.toCtx]
      split
      · rename_i hz
        have h0 : depth = 0 := beq_iff_eq.mp hz
        subst h0; simpa using hv
      · simpa [Nat.add_comm] using hv.liftN depth 0
  | .vlet _ _ :: Δ, ⟨_, _, hΔ⟩, depth, i + 1, hi =>
      lookupSpecZeta_closedN hΔ (Nat.lt_of_succ_lt_succ hi)

theorem lookupSpecZeta_levelWF {U : Nat} : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxLevelWF U Δ)
    (depth i : Nat), (lookupSpecZeta Δ depth i).LevelWF U
  | [], _, _, _ => trivial
  | .vlam _ :: _, _, _, 0 => trivial
  | .vlam _ :: _, ⟨_, hΔ⟩, depth, i + 1 => lookupSpecZeta_levelWF hΔ (depth + 1) i
  | .vlet _ v :: _, ⟨_, hv, _⟩, depth, 0 => by
      simp only [lookupSpecZeta]
      split
      · exact hv
      · exact (Spec.Expr.levelWF_liftN v depth 0).mpr hv
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩, depth, i + 1 => lookupSpecZeta_levelWF hΔ depth i

theorem lookupSpecZeta_targetOk {mode : LitMode} : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxTargetOk mode Δ)
    (depth i : Nat), mode.targetOk (lookupSpecZeta Δ depth i) = true
  | [], _, _, _ => by cases mode <;> rfl
  | .vlam _ :: _, _, _, 0 => by cases mode <;> rfl
  | .vlam _ :: _, ⟨_, hΔ⟩, depth, i + 1 => lookupSpecZeta_targetOk hΔ (depth + 1) i
  | .vlet _ v :: _, ⟨_, hv, _⟩, depth, 0 => by
      simp only [lookupSpecZeta]
      split
      · exact hv
      · rw [LitMode.targetOk_liftN]; exact hv
  | .vlet _ _ :: _, ⟨_, _, hΔ⟩, depth, i + 1 => lookupSpecZeta_targetOk hΔ depth i

theorem lookupSpecZeta_noLetLit {Δ : SpecZetaCtx} (hΔ : SpecZetaCtxNoLetLit Δ)
    (depth i : Nat) : specNoLetLit (lookupSpecZeta Δ depth i) = true :=
  lookupSpecZeta_targetOk (mode := .unary natLitUnaryBound) hΔ depth i

/-- Exact `Spec.Expr` mirror of `ZetaCtx.find?`: looks up surface de Bruijn index `i` in `Δ`,
returning `(expr, type)` lifted across enclosing `lam`/`forallE` binders (`depth`). -/
def SpecZetaCtx.findAux : SpecZetaCtx → Nat → Nat → Option (Spec.Expr × Spec.Expr)
  | [], _, _ => none
  | .vlam A :: _, depth, 0 =>
      some (.bvar depth, A.liftN (depth + 1) 0)
  | .vlam _ :: rest, depth, i + 1 =>
      SpecZetaCtx.findAux rest (depth + 1) i
  | .vlet A v :: _, depth, 0 =>
      some (if depth == 0 then v else v.liftN depth 0,
            if depth == 0 then A else A.liftN depth 0)
  | .vlet _ _ :: rest, depth, i + 1 =>
      SpecZetaCtx.findAux rest depth i

abbrev SpecZetaCtx.find? (Δ : SpecZetaCtx) (i : Nat) : Option (Spec.Expr × Spec.Expr) :=
  SpecZetaCtx.findAux Δ 0 i

theorem lookupSpecZeta_eq_findAux : ∀ {Δ : SpecZetaCtx} {depth i : Nat},
    i < Δ.length → ∃ A, SpecZetaCtx.findAux Δ depth i = some (lookupSpecZeta Δ depth i, A)
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | .vlam A :: _, depth, 0, _ => ⟨A.liftN (depth + 1) 0, rfl⟩
  | .vlam _ :: rest, depth, _ + 1, hi =>
      lookupSpecZeta_eq_findAux (Δ := rest) (depth := depth + 1) (Nat.lt_of_succ_lt_succ hi)
  | .vlet A _ :: _, depth, 0, _ => ⟨if depth == 0 then A else A.liftN depth 0, rfl⟩
  | .vlet _ _ :: rest, depth, _ + 1, hi =>
      lookupSpecZeta_eq_findAux (Δ := rest) (depth := depth) (Nat.lt_of_succ_lt_succ hi)

theorem lookupSpecZeta_eq_find? {Δ : SpecZetaCtx} {i : Nat} (hi : i < Δ.length) :
    ∃ A, SpecZetaCtx.find? Δ i = some (lookupSpecZeta Δ 0 i, A) :=
  lookupSpecZeta_eq_findAux hi

theorem findAux_fst_eq_lookupSpecZeta : ∀ {Δ : SpecZetaCtx} {depth i : Nat} {e A : Spec.Expr},
    SpecZetaCtx.findAux Δ depth i = some (e, A) → e = lookupSpecZeta Δ depth i
  | [], _, _, _, _, h => by cases h
  | .vlam _ :: _, _, 0, _, _, h => by cases h; rfl
  | .vlam _ :: rest, _, _ + 1, _, _, h => findAux_fst_eq_lookupSpecZeta (Δ := rest) h
  | .vlet _ _ :: _, _, 0, _, _, h => by cases h; rfl
  | .vlet _ _ :: rest, _, _ + 1, _, _, h => findAux_fst_eq_lookupSpecZeta (Δ := rest) h

theorem find?_fst_eq_lookupSpecZeta {Δ : SpecZetaCtx} {i : Nat} {e A : Spec.Expr}
    (h : SpecZetaCtx.find? Δ i = some (e, A)) : e = lookupSpecZeta Δ 0 i :=
  findAux_fst_eq_lookupSpecZeta h

/-- Environment-passing zeta-expansion on `Spec.Expr` (preserving `.proj`). -/
def specZetaEnv (Δ : SpecZetaCtx) : Spec.Expr → Spec.Expr
  | .bvar i => lookupSpecZeta Δ 0 i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .lit l => .lit l
  | .app f a => .app (specZetaEnv Δ f) (specZetaEnv Δ a)
  | .lam A b =>
      let A' := specZetaEnv Δ A
      .lam A' (specZetaEnv (.vlam A' :: Δ) b)
  | .forallE A b =>
      let A' := specZetaEnv Δ A
      .forallE A' (specZetaEnv (.vlam A' :: Δ) b)
  | .letE ty val body =>
      let ty' := specZetaEnv Δ ty
      let val' := specZetaEnv Δ val
      specZetaEnv (.vlet ty' val' :: Δ) body
  | .proj tn i s => .proj tn i (specZetaEnv Δ s)

namespace SharedExpansion

/-! The zeta expansion of a shared subterm can change with the surrounding
binders. Use the subterm address as a hint and check the whole context.
The equality theorem below lets the compiler choose this implementation. -/

open Mettapedia.Machines.CertifiedMemo
open Mettapedia.Languages.Lean.Spec (Expr)

deriving instance DecidableEq for SpecZetaEntry

def sameTerm (a b : Expr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

def sameScope (a b : SpecZetaCtx) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

abbrev Query := SpecZetaCtx × Expr

def same (a b : Query) : Decidable (a = b) :=
  match sameTerm a.2 b.2 with
  | .isFalse diff => .isFalse (fun eq => diff (congrArg Prod.snd eq))
  | .isTrue term =>
    match sameScope a.1 b.1 with
    | .isFalse diff => .isFalse (fun eq => diff (congrArg Prod.fst eq))
    | .isTrue scope => .isTrue (Prod.ext scope term)

abbrev evaluate (q : Query) := specZetaEnv q.1 q.2

def visit (ctx : SpecZetaCtx) (e : Expr) : Run evaluate (specZetaEnv ctx e) :=
  Run.visit (f := evaluate) same e (ctx,e) fun _ =>
    match e with
    | .app f x => (visit ctx f).pair Expr.app (fun _ => visit ctx x)
    | .lam A b =>
      (visit ctx A).bind fun dom agree =>
        ((visit (.vlam dom :: ctx) b).map (Expr.lam dom)).cast (by rw [agree]; rfl)
    | .forallE A b =>
      (visit ctx A).bind fun dom agree =>
        ((visit (.vlam dom :: ctx) b).map (Expr.forallE dom)).cast (by rw [agree]; rfl)
    | .letE A v b =>
      (visit ctx A).bind fun ty domain =>
        (visit ctx v).bind fun result val =>
          (visit (.vlet ty result :: ctx) b).cast (by rw [domain,val]; rfl)
    | .proj tn i x => (visit ctx x).map (Expr.proj tn i)
    | other => .pure (specZetaEnv ctx other)
termination_by structural e

def expand (ctx : SpecZetaCtx) (e : Expr) : Expr :=
  ((visit ctx e).result).val

theorem expand_eq (ctx : SpecZetaCtx) (e : Expr) :
    expand ctx e = specZetaEnv ctx e :=
  ((visit ctx e).result).property

theorem distinct_values (ty a b : Expr) (diff : a ≠ b) :
    expand [.vlet ty a] (.bvar 0) ≠ expand [.vlet ty b] (.bvar 0) := by
  rw [expand_eq,expand_eq]
  exact diff

theorem shifted (ty a : Expr) :
    expand [.vlet ty a] (.lam ty (.bvar 1)) =
      .lam (specZetaEnv [.vlet ty a] ty) (a.liftN 1 0) := by
  rw [expand_eq]
  rfl

@[csimp] theorem env_eq : @specZetaEnv = @expand := by
  funext ctx term
  exact (expand_eq ctx term).symm

end SharedExpansion

abbrev specZeta (e : Spec.Expr) : Spec.Expr := specZetaEnv [] e

theorem specZetaEnv_closedN : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxClosed Δ) {e : Spec.Expr},
    e.ClosedN Δ.length → (specZetaEnv Δ e).ClosedN (SpecZetaCtx.toCtx Δ).length
  | _, hΔ, .bvar _, hi => by simpa [specZetaEnv] using lookupSpecZeta_closedN hΔ (depth := 0) hi
  | _, _, .sort _, _ => trivial
  | _, _, .const _ _, _ => trivial
  | _, _, .lit _, _ => trivial
  | _, hΔ, .app _ _, ⟨h1, h2⟩ => ⟨specZetaEnv_closedN hΔ h1, specZetaEnv_closedN hΔ h2⟩
  | _, hΔ, .lam _ _, ⟨h1, h2⟩ =>
      have hA' := specZetaEnv_closedN hΔ h1
      ⟨hA', specZetaEnv_closedN (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .forallE _ _, ⟨h1, h2⟩ =>
      have hA' := specZetaEnv_closedN hΔ h1
      ⟨hA', specZetaEnv_closedN (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .letE _ _ _, ⟨h1, h2, h3⟩ =>
      have hty' := specZetaEnv_closedN hΔ h1
      have hval' := specZetaEnv_closedN hΔ h2
      specZetaEnv_closedN (Δ := .vlet _ _ :: _) ⟨hty', hval', hΔ⟩ h3
  | _, hΔ, .proj _ _ s, h1 => specZetaEnv_closedN (e := s) hΔ h1

theorem specZeta_closedN {e : Spec.Expr} (h : e.ClosedN 0) : (specZeta e).ClosedN 0 :=
  specZetaEnv_closedN (Δ := []) trivial h

theorem specZetaEnv_levelWF {U : Nat} : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxLevelWF U Δ)
    {e : Spec.Expr}, e.LevelWF U → (specZetaEnv Δ e).LevelWF U
  | _, hΔ, .bvar i, _ => lookupSpecZeta_levelWF hΔ 0 i
  | _, _, .sort _, h => h
  | _, _, .const _ _, h => h
  | _, _, .lit _, _ => trivial
  | _, hΔ, .app _ _, ⟨h1, h2⟩ => ⟨specZetaEnv_levelWF hΔ h1, specZetaEnv_levelWF hΔ h2⟩
  | _, hΔ, .lam _ _, ⟨h1, h2⟩ =>
      have hA' := specZetaEnv_levelWF hΔ h1
      ⟨hA', specZetaEnv_levelWF (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .forallE _ _, ⟨h1, h2⟩ =>
      have hA' := specZetaEnv_levelWF hΔ h1
      ⟨hA', specZetaEnv_levelWF (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h2⟩
  | _, hΔ, .letE _ _ _, ⟨h1, h2, h3⟩ =>
      have hty' := specZetaEnv_levelWF hΔ h1
      have hval' := specZetaEnv_levelWF hΔ h2
      specZetaEnv_levelWF (Δ := .vlet _ _ :: _) ⟨hty', hval', hΔ⟩ h3
  | _, hΔ, .proj _ _ s, h1 => specZetaEnv_levelWF (e := s) hΔ h1

theorem specZeta_levelWF {U : Nat} {e : Spec.Expr} (h : e.LevelWF U) : (specZeta e).LevelWF U :=
  specZetaEnv_levelWF (Δ := []) trivial h

theorem specZetaEnv_targetOk {mode : LitMode} : ∀ {Δ : SpecZetaCtx} (_ : SpecZetaCtxTargetOk mode Δ) {e : Spec.Expr},
    mode.allowsLit e = true → mode.targetOk (specZetaEnv Δ e) = true
  | _, hΔ, .bvar i, _ => lookupSpecZeta_targetOk hΔ 0 i
  | _, _, .sort _, _ => by cases mode <;> rfl
  | _, _, .const _ _, _ => by cases mode <;> rfl
  | _, _, .lit l, h => by
      cases mode with
      | unary _ => cases h
      | compactNat _ => cases l with | natVal _ => rfl | strVal _ => cases h
      | compact _ _ => rfl
  | _, hΔ, .app f a, h => by
      rw [LitMode.allowsLit_app, Bool.and_eq_true] at h
      simp only [specZetaEnv, LitMode.targetOk_app, Bool.and_eq_true]
      exact ⟨specZetaEnv_targetOk hΔ h.1, specZetaEnv_targetOk hΔ h.2⟩
  | _, hΔ, .lam A b, h => by
      rw [LitMode.allowsLit_lam, Bool.and_eq_true] at h
      have hA' := specZetaEnv_targetOk hΔ h.1
      simp only [specZetaEnv, LitMode.targetOk_lam, Bool.and_eq_true]
      exact ⟨hA', specZetaEnv_targetOk (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h.2⟩
  | _, hΔ, .forallE A b, h => by
      rw [LitMode.allowsLit_forallE, Bool.and_eq_true] at h
      have hA' := specZetaEnv_targetOk hΔ h.1
      simp only [specZetaEnv, LitMode.targetOk_forallE, Bool.and_eq_true]
      exact ⟨hA', specZetaEnv_targetOk (Δ := .vlam _ :: _) ⟨hA', hΔ⟩ h.2⟩
  | _, hΔ, .letE ty val body, h => by
      rw [LitMode.allowsLit_letE, Bool.and_eq_true, Bool.and_eq_true] at h
      have hty' := specZetaEnv_targetOk hΔ h.1.1
      have hval' := specZetaEnv_targetOk hΔ h.1.2
      exact specZetaEnv_targetOk (Δ := .vlet _ _ :: _) ⟨hty', hval', hΔ⟩ h.2
  | _, hΔ, .proj _ _ s, h => by
      rw [LitMode.allowsLit_proj] at h
      simp only [specZetaEnv, LitMode.targetOk_proj]
      exact specZetaEnv_targetOk (e := s) hΔ h

theorem specZeta_targetOk {mode : LitMode} {e : Spec.Expr} (h : mode.allowsLit e = true) :
    mode.targetOk (specZeta e) = true :=
  specZetaEnv_targetOk (Δ := []) trivial h

theorem specZetaEnv_noLetLit {Δ : SpecZetaCtx} (hΔ : SpecZetaCtxNoLetLit Δ) {e : Spec.Expr}
    (h : specNoLit e = true) : specNoLetLit (specZetaEnv Δ e) = true :=
  specZetaEnv_targetOk (mode := .unary natLitUnaryBound) hΔ h

theorem specZeta_noLetLit {e : Spec.Expr} (h : specNoLit e = true) :
    specNoLetLit (specZeta e) = true :=
  specZeta_targetOk (mode := .unary natLitUnaryBound) h

private def SpecAllVlam : SpecZetaCtx → Prop
  | [] => True
  | .vlam _ :: Δ => SpecAllVlam Δ
  | .vlet _ _ :: _ => False

private theorem lookupSpecZeta_allVlam : ∀ {Δ : SpecZetaCtx} (_ : SpecAllVlam Δ) (depth i : Nat),
    lookupSpecZeta Δ depth i = .bvar (depth + i)
  | [], _, _, _ => rfl
  | .vlam _ :: _, _, _, 0 => rfl
  | .vlam _ :: rest, hΔ, depth, i + 1 => by
      simp only [lookupSpecZeta]
      rw [lookupSpecZeta_allVlam (Δ := rest) hΔ]
      congr 1; omega
  | .vlet _ _ :: _, hΔ, _, _ => False.elim hΔ

private theorem specZetaEnv_of_targetOk {mode : LitMode} : ∀ {Δ : SpecZetaCtx} (_ : SpecAllVlam Δ) {e : Spec.Expr},
    mode.targetOk e = true → specZetaEnv Δ e = e
  | _, hΔ, .bvar i, _ => by simpa [specZetaEnv] using lookupSpecZeta_allVlam hΔ 0 i
  | _, _, .sort _, _ => rfl
  | _, _, .const _ _, _ => rfl
  | _, _, .lit l, h => by
      cases mode with
      | unary _ => cases h
      | compactNat _ => cases l with | natVal _ => rfl | strVal _ => cases h
      | compact _ _ => rfl
  | _, _, .letE _ _ _, h => by cases mode <;> cases h
  | _, hΔ, .app f a, h => by
      rw [LitMode.targetOk_app, Bool.and_eq_true] at h
      simp [specZetaEnv, specZetaEnv_of_targetOk hΔ h.1, specZetaEnv_of_targetOk hΔ h.2]
  | _, hΔ, .lam A b, h => by
      rw [LitMode.targetOk_lam, Bool.and_eq_true] at h
      have hA := specZetaEnv_of_targetOk hΔ h.1
      simp [specZetaEnv, hA, specZetaEnv_of_targetOk (Δ := .vlam A :: _) hΔ h.2]
  | _, hΔ, .forallE A b, h => by
      rw [LitMode.targetOk_forallE, Bool.and_eq_true] at h
      have hA := specZetaEnv_of_targetOk hΔ h.1
      simp [specZetaEnv, hA, specZetaEnv_of_targetOk (Δ := .vlam A :: _) hΔ h.2]
  | _, hΔ, .proj _ _ s, h => by
      rw [LitMode.targetOk_proj] at h
      simp [specZetaEnv, specZetaEnv_of_targetOk (e := s) hΔ h]

theorem specZeta_of_targetOk {mode : LitMode} {e : Spec.Expr} (h : mode.targetOk e = true) :
    specZeta e = e :=
  specZetaEnv_of_targetOk (Δ := []) trivial h

theorem specZeta_of_noLetLit {e : Spec.Expr} (h : specNoLetLit e = true) : specZeta e = e :=
  specZeta_of_targetOk (mode := .unary natLitUnaryBound) h

theorem specZeta_of_noLetNoStr {e : Spec.Expr} (h : specNoLetNoStr e = true) : specZeta e = e :=
  specZeta_of_targetOk (mode := .compactNat maxNatLitInputDigits) h

theorem specZeta_of_noLet {e : Spec.Expr} (h : specNoLet e = true) : specZeta e = e :=
  specZeta_of_targetOk (mode := .compact maxNatLitInputDigits maxStrLitLen) h

/-- Capped post-zeta AST node count of a `Spec.Expr`, computed WITHOUT allocating the expanded
`Spec.Expr`. Stops as soon as any subexpression or `letE` binding value exceeds `limit`. -/
def specZetaSizeCapped (limit : Nat) (env : List Nat) : Spec.Expr → Nat
  | .bvar i => (env[i]?).getD 1
  | .sort _ | .const _ _ | .lit _ => 1
  | .app f a =>
    let sf := specZetaSizeCapped limit env f
    if sf > limit then limit + 1
    else
      let sa := specZetaSizeCapped (limit - sf) env a
      if sf + sa ≥ limit then limit + 1 else sf + sa + 1
  | .lam A b | .forallE A b =>
    let sA := specZetaSizeCapped limit env A
    if sA > limit then limit + 1
    else
      let sb := specZetaSizeCapped (limit - sA) (1 :: env) b
      if sA + sb ≥ limit then limit + 1 else sA + sb + 1
  | .letE A v b =>
    let sA := specZetaSizeCapped limit env A
    if sA > limit then limit + 1
    else
      let sv := specZetaSizeCapped limit env v
      if sv > limit then limit + 1
      else specZetaSizeCapped limit (sv :: env) b
  | .proj _ _ s =>
    let ss := specZetaSizeCapped limit env s
    if ss ≥ limit then limit + 1 else ss + 1

/-- A typing obligation `ctx ⊢ val ≡ val : type` generated syntactically by a `letE` node
inside a `Spec.Expr` declaration under literal mode `mode`. -/
structure ProjLetObligationM (mode : LitMode) where
  uvars : Nat
  ctx : List Spec.Expr
  val : Spec.Expr
  type : Spec.Expr
  ctxClosed : SpecCtxClosed ctx
  valClosed : val.ClosedN ctx.length
  typeClosed : type.ClosedN ctx.length
  ctxLevelWF : SpecCtxLevelWF uvars ctx
  valLevelWF : val.LevelWF uvars
  typeLevelWF : type.LevelWF uvars
  ctxNoLetLit : SpecCtxTargetOk mode ctx
  valNoLetLit : mode.targetOk val = true
  typeNoLetLit : mode.targetOk type = true

abbrev ProjLetObligation := ProjLetObligationM (.unary natLitUnaryBound)

/-- Collect all `letE` typing obligations of `e : Spec.Expr` in deterministic `TrExprS` order
(`ty`, then `val`, then `⟨Δ.toCtx, val', ty'⟩`, then `body`), sharing `val'` across `body`. -/
def collectSpecLetObligationsM (mode : LitMode) (U : Nat) (Δ : SpecZetaCtx)
    (hΔc : SpecZetaCtxClosed Δ) (hΔl : SpecZetaCtxLevelWF U Δ) (hΔn : SpecZetaCtxTargetOk mode Δ) :
    (e : Spec.Expr) → e.ClosedN Δ.length → e.LevelWF U → mode.allowsLit e = true → List (ProjLetObligationM mode)
  | .bvar _, _, _, _ => []
  | .sort _, _, _, _ => []
  | .const _ _, _, _, _ => []
  | .lit l, _, _, hnl => by
      cases mode with
      | unary _ => cases hnl
      | compactNat _ => cases l with | natVal _ => exact [] | strVal _ => cases hnl
      | compact _ _ => exact []
  | .app f a, hcl, hlw, hnl =>
      have hnl' : mode.allowsLit f = true ∧ mode.allowsLit a = true := by
        cases mode with
        | unary _ | compactNat _ => exact (Bool.and_eq_true _ _).mp hnl
        | compact _ _ => exact ⟨rfl, rfl⟩
      collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn f hcl.1 hlw.1 hnl'.1 ++
        collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn a hcl.2 hlw.2 hnl'.2
  | .lam A b, hcl, hlw, hnl =>
      have hnl' : mode.allowsLit A = true ∧ mode.allowsLit b = true := by
        cases mode with
        | unary _ | compactNat _ => exact (Bool.and_eq_true _ _).mp hnl
        | compact _ _ => exact ⟨rfl, rfl⟩
      let A' := specZetaEnv Δ A
      let hA'c := specZetaEnv_closedN hΔc hcl.1
      let hA'l := specZetaEnv_levelWF hΔl hlw.1
      let hA'n := specZetaEnv_targetOk hΔn hnl'.1
      collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn A hcl.1 hlw.1 hnl'.1 ++
        collectSpecLetObligationsM mode U (.vlam A' :: Δ) ⟨hA'c, hΔc⟩ ⟨hA'l, hΔl⟩ ⟨hA'n, hΔn⟩ b hcl.2 hlw.2 hnl'.2
  | .forallE A b, hcl, hlw, hnl =>
      have hnl' : mode.allowsLit A = true ∧ mode.allowsLit b = true := by
        cases mode with
        | unary _ | compactNat _ => exact (Bool.and_eq_true _ _).mp hnl
        | compact _ _ => exact ⟨rfl, rfl⟩
      let A' := specZetaEnv Δ A
      let hA'c := specZetaEnv_closedN hΔc hcl.1
      let hA'l := specZetaEnv_levelWF hΔl hlw.1
      let hA'n := specZetaEnv_targetOk hΔn hnl'.1
      collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn A hcl.1 hlw.1 hnl'.1 ++
        collectSpecLetObligationsM mode U (.vlam A' :: Δ) ⟨hA'c, hΔc⟩ ⟨hA'l, hΔl⟩ ⟨hA'n, hΔn⟩ b hcl.2 hlw.2 hnl'.2
  | .letE ty val body, hcl, hlw, hnl =>
      have hnl1 : (mode.allowsLit ty && mode.allowsLit val) = true ∧ mode.allowsLit body = true := by
        cases mode with
        | unary _ | compactNat _ => exact (Bool.and_eq_true _ _).mp hnl
        | compact _ _ => exact ⟨rfl, rfl⟩
      have hnl2 : mode.allowsLit ty = true ∧ mode.allowsLit val = true :=
        (Bool.and_eq_true _ _).mp hnl1.1
      let ty' := specZetaEnv Δ ty
      let val' := specZetaEnv Δ val
      let hty'c := specZetaEnv_closedN hΔc hcl.1
      let hval'c := specZetaEnv_closedN hΔc hcl.2.1
      let hty'l := specZetaEnv_levelWF hΔl hlw.1
      let hval'l := specZetaEnv_levelWF hΔl hlw.2.1
      let hty'n := specZetaEnv_targetOk hΔn hnl2.1
      let hval'n := specZetaEnv_targetOk hΔn hnl2.2
      let ob : ProjLetObligationM mode := {
        uvars := U
        ctx := SpecZetaCtx.toCtx Δ
        val := val'
        type := ty'
        ctxClosed := hΔc.toCtxClosed
        valClosed := hval'c
        typeClosed := hty'c
        ctxLevelWF := hΔl.toCtxLevelWF
        valLevelWF := hval'l
        typeLevelWF := hty'l
        ctxNoLetLit := hΔn.toCtxTargetOk
        valNoLetLit := hval'n
        typeNoLetLit := hty'n
      }
      collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn ty hcl.1 hlw.1 hnl2.1 ++
        collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn val hcl.2.1 hlw.2.1 hnl2.2 ++
        [ob] ++
        collectSpecLetObligationsM mode U (.vlet ty' val' :: Δ)
          ⟨hty'c, hval'c, hΔc⟩ ⟨hty'l, hval'l, hΔl⟩ ⟨hty'n, hval'n, hΔn⟩
          body hcl.2.2 hlw.2.2 hnl1.2
  | .proj _ _ s, hcl, hlw, hnl =>
      have hnl' : mode.allowsLit s = true := by cases mode <;> exact hnl
      collectSpecLetObligationsM mode U Δ hΔc hΔl hΔn s hcl hlw hnl'

abbrev collectSpecLetObligations := collectSpecLetObligationsM (.unary natLitUnaryBound)

/-! ## Natural-number literal unary constructor translation (`Spec.Expr`) -/

/-- Unary constructor form `Nat.succ^n Nat.zero` as a `Spec.Expr`. -/
def natLitSpecExpr : Nat → Spec.Expr
  | 0 => .const natLitZeroName []
  | n + 1 => .app (.const natLitSuccName []) (natLitSpecExpr n)

theorem natLitSpecExpr_closedN (n k : Nat) : (natLitSpecExpr n).ClosedN k := by
  induction n with
  | zero => trivial
  | succ k ih => exact ⟨trivial, ih⟩

theorem natLitSpecExpr_levelWF (n u : Nat) : (natLitSpecExpr n).LevelWF u := by
  induction n with
  | zero => simp [natLitSpecExpr, Spec.Expr.LevelWF]
  | succ k ih => exact ⟨by simp [Spec.Expr.LevelWF], ih⟩

theorem natLitSpecExpr_noLetLit (n : Nat) : specNoLetLit (natLitSpecExpr n) = true := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natLitSpecExpr, specNoLetLit, ih]

theorem natLitSpecExpr_injective {m n : Nat} (h : natLitSpecExpr m = natLitSpecExpr n) : m = n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ k => cases h
  | succ j ih =>
      cases n with
      | zero => cases h
      | succ k =>
          simp only [natLitSpecExpr] at h
          injection h with _ h'
          exact congrArg Nat.succ (ih h')

/-- Expand every `.lit (.natVal n)` inside a `Spec.Expr` to unary constructor form
`natLitSpecExpr n`, preserving `.letE`, `.proj`, and all other constructors verbatim. -/
def expandNatLits : Spec.Expr → Spec.Expr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .lit (.natVal n) => natLitSpecExpr n
  | .lit (.strVal s) => .lit (.strVal s)
  | .app f a => .app (expandNatLits f) (expandNatLits a)
  | .lam A b => .lam (expandNatLits A) (expandNatLits b)
  | .forallE A b => .forallE (expandNatLits A) (expandNatLits b)
  | .letE A v b => .letE (expandNatLits A) (expandNatLits v) (expandNatLits b)
  | .proj tn i s => .proj tn i (expandNatLits s)

/-- Check that every literal in `e : Spec.Expr` is a natural-number literal `≤ bound`
(no string literals and no natural-number literal exceeding `bound`). -/
def specNatLitsBounded (bound : Nat) : Spec.Expr → Bool
  | .bvar _ | .sort _ | .const _ _ => true
  | .lit (.natVal n) => decide (n ≤ bound)
  | .lit (.strVal _) => false
  | .app f a => specNatLitsBounded bound f && specNatLitsBounded bound a
  | .lam A b | .forallE A b => specNatLitsBounded bound A && specNatLitsBounded bound b
  | .letE A v b => specNatLitsBounded bound A && specNatLitsBounded bound v && specNatLitsBounded bound b
  | .proj _ _ s => specNatLitsBounded bound s

theorem specNatLitsBounded_of_noLit {bound : Nat} : ∀ {e : Spec.Expr},
    specNoLit e = true → specNatLitsBounded bound e = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, h => by cases h
  | .app f a, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [specNatLitsBounded, specNatLitsBounded_of_noLit h.1, specNatLitsBounded_of_noLit h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [specNatLitsBounded, specNatLitsBounded_of_noLit h.1, specNatLitsBounded_of_noLit h.2]
  | .letE A v b, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [specNatLitsBounded, specNatLitsBounded_of_noLit h.1.1,
        specNatLitsBounded_of_noLit h.1.2, specNatLitsBounded_of_noLit h.2]
  | .proj _ _ s, h => specNatLitsBounded_of_noLit (e := s) h

theorem expandNatLits_of_noLit : ∀ {e : Spec.Expr}, specNoLit e = true → expandNatLits e = e
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit _, h => by cases h
  | .app f a, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [expandNatLits, expandNatLits_of_noLit h.1, expandNatLits_of_noLit h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [expandNatLits, expandNatLits_of_noLit h.1, expandNatLits_of_noLit h.2]
  | .letE A v b, h => by
      simp only [specNoLit, Bool.and_eq_true] at h
      simp [expandNatLits, expandNatLits_of_noLit h.1.1, expandNatLits_of_noLit h.1.2,
        expandNatLits_of_noLit h.2]
  | .proj _ _ s, h => by
      simp [expandNatLits, expandNatLits_of_noLit (e := s) h]

theorem expandNatLits_closedN : ∀ {e : Spec.Expr} {k : Nat},
    e.ClosedN k → (expandNatLits e).ClosedN k
  | .bvar _, _, h => h
  | .sort _, _, _ => trivial
  | .const _ _, _, _ => trivial
  | .lit (.natVal n), k, _ => natLitSpecExpr_closedN n k
  | .lit (.strVal _), _, _ => trivial
  | .app _ _, _, ⟨h1, h2⟩ => ⟨expandNatLits_closedN h1, expandNatLits_closedN h2⟩
  | .lam _ _, _, ⟨h1, h2⟩ => ⟨expandNatLits_closedN h1, expandNatLits_closedN h2⟩
  | .forallE _ _, _, ⟨h1, h2⟩ => ⟨expandNatLits_closedN h1, expandNatLits_closedN h2⟩
  | .letE _ _ _, _, ⟨h1, h2, h3⟩ =>
      ⟨expandNatLits_closedN h1, expandNatLits_closedN h2, expandNatLits_closedN h3⟩
  | .proj _ _ s, _, h => expandNatLits_closedN (e := s) h

theorem expandNatLits_levelWF {U : Nat} : ∀ {e : Spec.Expr},
    e.LevelWF U → (expandNatLits e).LevelWF U
  | .bvar _, _ => trivial
  | .sort _, h => h
  | .const _ _, h => h
  | .lit (.natVal n), _ => natLitSpecExpr_levelWF n U
  | .lit (.strVal _), _ => trivial
  | .app _ _, ⟨h1, h2⟩ => ⟨expandNatLits_levelWF h1, expandNatLits_levelWF h2⟩
  | .lam _ _, ⟨h1, h2⟩ => ⟨expandNatLits_levelWF h1, expandNatLits_levelWF h2⟩
  | .forallE _ _, ⟨h1, h2⟩ => ⟨expandNatLits_levelWF h1, expandNatLits_levelWF h2⟩
  | .letE _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨expandNatLits_levelWF h1, expandNatLits_levelWF h2, expandNatLits_levelWF h3⟩
  | .proj _ _ s, h => expandNatLits_levelWF (e := s) h

theorem expandNatLits_noLit {bound : Nat} : ∀ {e : Spec.Expr},
    specNatLitsBounded bound e = true → specNoLit (expandNatLits e) = true
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, _ => rfl
  | .lit (.natVal n), _ => specNoLit_of_noLetLit (natLitSpecExpr_noLetLit n)
  | .lit (.strVal _), h => by cases h
  | .app f a, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [expandNatLits, specNoLit, expandNatLits_noLit h.1, expandNatLits_noLit h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [expandNatLits, specNoLit, expandNatLits_noLit h.1, expandNatLits_noLit h.2]
  | .letE A v b, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [expandNatLits, specNoLit, expandNatLits_noLit h.1.1, expandNatLits_noLit h.1.2,
        expandNatLits_noLit h.2]
  | .proj _ _ s, h => expandNatLits_noLit (e := s) h

theorem specNoLit_eq_specNoNatLit_of_natBounded {bound : Nat} : ∀ {e : Spec.Expr},
    specNatLitsBounded bound e = true → specNoLit e = specNoNatLit e
  | .bvar _, _ | .sort _, _ | .const _ _, _ => rfl
  | .lit (.natVal _), _ => rfl
  | .lit (.strVal _), h => by cases h
  | .app f a, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [specNoLit, specNoNatLit,
        specNoLit_eq_specNoNatLit_of_natBounded h.1,
        specNoLit_eq_specNoNatLit_of_natBounded h.2]
  | .lam A b, h | .forallE A b, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [specNoLit, specNoNatLit,
        specNoLit_eq_specNoNatLit_of_natBounded h.1,
        specNoLit_eq_specNoNatLit_of_natBounded h.2]
  | .letE A v b, h => by
      simp only [specNatLitsBounded, Bool.and_eq_true] at h
      simp [specNoLit, specNoNatLit,
        specNoLit_eq_specNoNatLit_of_natBounded h.1.1,
        specNoLit_eq_specNoNatLit_of_natBounded h.1.2,
        specNoLit_eq_specNoNatLit_of_natBounded h.2]
  | .proj _ _ s, h => specNoLit_eq_specNoNatLit_of_natBounded (e := s) h

/-- Mode-dependent literal bound check on as-written `Spec.Expr`. -/
def LitMode.rawBoundOk : LitMode → Spec.Expr → Bool
  | .unary bound => specNatLitsBounded bound
  | .compactNat _ => specNoStr
  | .compact _ _ => fun _ => true

/-- Mode-dependent literal lowering: expand `Nat` literals to unary in `.unary`, keep verbatim (`id`) in compact modes. -/
def LitMode.lowerLits : LitMode → Spec.Expr → Spec.Expr
  | .unary _ => expandNatLits
  | .compactNat _ => id
  | .compact _ _ => id

theorem LitMode.rawBoundOk_of_allowsLit (mode : LitMode) {e : Spec.Expr}
    (h : mode.allowsLit e = true) : mode.rawBoundOk e = true := by
  cases mode with
  | unary _ => exact specNatLitsBounded_of_noLit h
  | compactNat _ => exact h
  | compact _ _ => rfl

theorem LitMode.lowerLits_of_allowsLit (mode : LitMode) {e : Spec.Expr}
    (h : mode.allowsLit e = true) : mode.lowerLits e = e := by
  cases mode with
  | unary _ => exact expandNatLits_of_noLit h
  | compactNat _ => rfl
  | compact _ _ => rfl

theorem LitMode.lowerLits_closedN (mode : LitMode) {e : Spec.Expr} {k : Nat}
    (h : e.ClosedN k) : (mode.lowerLits e).ClosedN k := by
  cases mode with
  | unary _ => exact expandNatLits_closedN h
  | compactNat _ => exact h
  | compact _ _ => exact h

theorem LitMode.lowerLits_levelWF (mode : LitMode) {U : Nat} {e : Spec.Expr}
    (h : e.LevelWF U) : (mode.lowerLits e).LevelWF U := by
  cases mode with
  | unary _ => exact expandNatLits_levelWF h
  | compactNat _ => exact h
  | compact _ _ => exact h

theorem LitMode.lowerLits_allowsLit (mode : LitMode) {e : Spec.Expr}
    (h : mode.rawBoundOk e = true) : mode.allowsLit (mode.lowerLits e) = true := by
  cases mode with
  | unary _ => exact expandNatLits_noLit h
  | compactNat _ => exact h
  | compact _ _ => rfl

/-- Bundled original `letE`-preserving `Spec.Expr` surface expression for a zeta-expanded `target`,
together with the true as-written `Spec.Expr` (`asWritten`) retaining `.letE`, `.proj`, and
literals verbatim prior to mode-dependent literal lowering (`expandNatLits` in `.unary`,
`id` in compact modes) and zeta reduction. -/
structure SpecRawExprM (mode : LitMode) (U : Nat) (target : Spec.Expr) where
  expr : Spec.Expr
  closed : expr.ClosedN 0
  levelWF : expr.LevelWF U
  noLit : mode.allowsLit expr = true
  zeta_eq : specZeta expr = target
  asWritten : Spec.Expr
  asWrittenClosed : asWritten.ClosedN 0
  asWrittenLevelWF : asWritten.LevelWF U
  asWrittenNatBounded : mode.rawBoundOk asWritten = true
  expand_eq : mode.lowerLits asWritten = expr

abbrev SpecRawExpr (U : Nat) (target : Spec.Expr) :=
  SpecRawExprM (.unary natLitUnaryBound) U target

def SpecRawExprM.ofTargetOk {mode : LitMode} {U : Nat} {target : Spec.Expr}
    (hcl : target.ClosedN 0) (hlw : target.LevelWF U) (hnl : mode.targetOk target = true) :
    SpecRawExprM mode U target :=
  let hAllow := mode.allowsLit_of_targetOk hnl
  { expr := target
    closed := hcl
    levelWF := hlw
    noLit := hAllow
    zeta_eq := specZeta_of_targetOk hnl
    asWritten := target
    asWrittenClosed := hcl
    asWrittenLevelWF := hlw
    asWrittenNatBounded := mode.rawBoundOk_of_allowsLit hAllow
    expand_eq := mode.lowerLits_of_allowsLit hAllow }

abbrev SpecRawExpr.ofNoLetLit {U : Nat} {target : Spec.Expr}
    (hcl : target.ClosedN 0) (hlw : target.LevelWF U) (hnl : specNoLetLit target = true) :
    SpecRawExpr U target :=
  SpecRawExprM.ofTargetOk (mode := .unary natLitUnaryBound) hcl hlw hnl

/-! ## Raw projection-capable expression AST and decoded declarations -/

inductive RawProjExpr where
  | bvar (i : Nat)
  | sort (l : RawLevel)
  | const (c : Lean.Name) (ls : List RawLevel)
  | app (f a : RawProjExpr)
  | lam (A b : RawProjExpr)
  | forallE (A b : RawProjExpr)
  | letE (A v b : RawProjExpr)
  | proj (typeName : Lean.Name) (idx : Nat) (struct : RawProjExpr)
  | natVal (val : Option Nat)
  | strVal (val : String)
  | unsupported (kind : String)
  deriving Repr, Inhabited

/-- Resolve a `RawProjExpr` directly into its as-written `Spec.Expr` under `mode`, preserving
`.letE`, `.proj`, `.lit (.natVal n)`, and (in `.compact`) `.lit (.strVal s)` verbatim (declining
`Nat` literals when `hasNatLits = false` or exceeding mode bounds, and declining `String` literals
outside `.compact` or exceeding `maxStrLen`). -/
def resolveProjExprAsWrittenWith (mode : LitMode) (hasNatLits : Bool) (params : List Lean.Name) :
    RawProjExpr → DecodeOutcome Spec.Expr
  | .bvar i => .ok (.bvar i)
  | .sort l =>
      match resolveLevel params l with
      | .ok vl => .ok (.sort vl)
      | .error e => .rejected e
  | .const c ls =>
      match ls.mapM (resolveLevel params) with
      | .ok vls => .ok (.const c vls)
      | .error e => .rejected e
  | .app f a => do
      let vf ← resolveProjExprAsWrittenWith mode hasNatLits params f
      let va ← resolveProjExprAsWrittenWith mode hasNatLits params a
      return .app vf va
  | .lam A b => do
      let vA ← resolveProjExprAsWrittenWith mode hasNatLits params A
      let vb ← resolveProjExprAsWrittenWith mode hasNatLits params b
      return .lam vA vb
  | .forallE A b => do
      let vA ← resolveProjExprAsWrittenWith mode hasNatLits params A
      let vb ← resolveProjExprAsWrittenWith mode hasNatLits params b
      return .forallE vA vb
  | .letE A v b => do
      let vA ← resolveProjExprAsWrittenWith mode hasNatLits params A
      let vv ← resolveProjExprAsWrittenWith mode hasNatLits params v
      let vb ← resolveProjExprAsWrittenWith mode hasNatLits params b
      return .letE vA vv vb
  | .proj tn i s => do
      let vs ← resolveProjExprAsWrittenWith mode hasNatLits params s
      return .proj tn i vs
  | .natVal n? =>
      if !hasNatLits then
        .declined "Nat literal requires admitted Nat inductive (Nat, Nat.zero, Nat.succ)"
      else
        match mode, n? with
        | .unary bound, none =>
            .declined s!"Nat literal too large for unary translation (n > {bound})"
        | .unary bound, some n =>
            if n ≤ bound then .ok (.lit (.natVal n))
            else .declined s!"Nat literal too large for unary translation (n > {bound})"
        | .compactNat maxDigits, none | .compact maxDigits _, none =>
            .declined s!"Nat literal exceeds input digit limit ({maxDigits} digits)"
        | .compactNat _, some n | .compact _ _, some n =>
            .ok (.lit (.natVal n))
  | .strVal s =>
      match mode with
      | .unary _ | .compactNat _ =>
          .declined "unsupported expression constructor 'strVal'"
      | .compact _ maxStrLen =>
          if maxStrLen > 0 && s.length > maxStrLen then
            .declined s!"String literal length {s.length} exceeds limit ({maxStrLen} chars; raise with --max-str-len <N> or 0 for unlimited)"
          else
            .ok (.lit (.strVal s))
  | .unsupported k => .declined s!"unsupported expression constructor '{k}'"

namespace SharedSource

/-! The literal policy and universe parameter names are fixed for the
lifetime of a resolution table. Preserve both the first failing operand
and the distinction between refusal and an unsupported form. -/

open Mettapedia.Machines.CertifiedMemo
open Mettapedia.Tools.Formats.Lean.ArenaNDJSON (DecodeOutcome RawLevel)
open Mettapedia.Languages.Lean.Spec (Expr)

deriving instance DecidableEq for RawLevel
deriving instance DecidableEq for RawProjExpr

def same (a b : RawProjExpr) : Decidable (a = b) :=
  withPtrEqDecEq withPtrEq (fun _ _ _ _ => rfl) a b fun _ => inferInstance

abbrev Resolver := RawProjExpr → DecodeOutcome Expr

def feed {f : Resolver} {x : DecodeOutcome Expr} {g : Expr → DecodeOutcome Expr}
    (first : Run f x) (next : ∀ a, Run f (g a)) : Run f (x >>= g) :=
  first.bind fun result h => by
    subst x
    cases result with
    | ok expr => exact next expr
    | declined msg => exact .pure (DecodeOutcome.declined (α := Expr) msg)
    | rejected msg => exact .pure (DecodeOutcome.rejected (α := Expr) msg)

variable (mode : LitMode) (lit : Bool) (ns : List Lean.Name)

/-- The reference resolver's one-node computation is used unchanged
at the leaves. On all other nodes only the recursion is replaced. -/
def visit (x : RawProjExpr) :
    Run (resolveProjExprAsWrittenWith mode lit ns) (resolveProjExprAsWrittenWith mode lit ns x) :=
  Run.visit same x x fun _ =>
    match x with
    | .app f a =>
      feed (visit f) fun fn =>
        (visit a).map (fun r => do return Expr.app fn (← r))
    | .lam A b =>
      feed (visit A) fun dom =>
        (visit b).map (fun r => do return Expr.lam dom (← r))
    | .forallE A b =>
      feed (visit A) fun dom =>
        (visit b).map (fun r => do return Expr.forallE dom (← r))
    | .letE A v b =>
      feed (visit A) fun dom =>
        feed (visit v) fun arg =>
          (visit b).map (fun r => do return Expr.letE dom arg (← r))
    | .proj tn i s =>
      (visit s).map (fun r => do return Expr.proj tn i (← r))
    | other => .pure (resolveProjExprAsWrittenWith mode lit ns other)
termination_by structural x

def resolve (x : RawProjExpr) : DecodeOutcome Expr :=
  ((visit mode lit ns x).result).val

theorem resolve_eq (x : RawProjExpr) :
    resolve mode lit ns x = resolveProjExprAsWrittenWith mode lit ns x :=
  ((visit mode lit ns x).result).property

@[csimp] theorem raw_eq : @resolveProjExprAsWrittenWith = @resolve := by
  funext mode lit ns term
  exact (resolve_eq mode lit ns term).symm

end SharedSource

abbrev resolveProjExprAsWritten (hasNatLits : Bool) (params : List Lean.Name) :
    RawProjExpr → DecodeOutcome Spec.Expr :=
  resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params

theorem resolveProjExprAsWrittenWith_rawBoundOk {mode : LitMode} {hasNatLits : Bool}
    {params : List Lean.Name} {raw : RawProjExpr} {e : Spec.Expr}
    (h : resolveProjExprAsWrittenWith mode hasNatLits params raw = .ok e) :
    mode.rawBoundOk e = true := by
  induction raw generalizing e with
  | bvar _ => cases h; cases mode <;> rfl
  | sort l =>
      simp only [resolveProjExprAsWrittenWith] at h
      cases hl : resolveLevel params l with
      | error _ => simp [hl] at h
      | ok vl => simp [hl] at h; cases h; cases mode <;> rfl
  | const c ls =>
      simp only [resolveProjExprAsWrittenWith] at h
      cases hl : ls.mapM (resolveLevel params) with
      | error _ => simp [hl] at h
      | ok vls => simp [hl] at h; cases h; cases mode <;> rfl
  | app f a ihf iha =>
      simp only [resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hf : resolveProjExprAsWrittenWith mode hasNatLits params f with
      | declined _ => simp [hf] at h
      | rejected _ => simp [hf] at h
      | ok vf =>
          cases ha : resolveProjExprAsWrittenWith mode hasNatLits params a with
          | declined _ => simp [hf, ha] at h
          | rejected _ => simp [hf, ha] at h
          | ok va =>
              simp [hf, ha] at h; cases h
              have h1 := ihf hf; have h2 := iha ha
              cases mode with
              | unary _ | compactNat _ =>
                  simp [LitMode.rawBoundOk, specNatLitsBounded, specNoStr] at h1 h2 ⊢
                  exact ⟨h1, h2⟩
              | compact _ _ => rfl
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprAsWrittenWith mode hasNatLits params A with
      | declined _ => simp [hA] at h
      | rejected _ => simp [hA] at h
      | ok vA =>
          cases hb : resolveProjExprAsWrittenWith mode hasNatLits params b with
          | declined _ => simp [hA, hb] at h
          | rejected _ => simp [hA, hb] at h
          | ok vb =>
              simp [hA, hb] at h; cases h
              have h1 := ihA hA; have h2 := ihb hb
              cases mode with
              | unary _ | compactNat _ =>
                  simp [LitMode.rawBoundOk, specNatLitsBounded, specNoStr] at h1 h2 ⊢
                  exact ⟨h1, h2⟩
              | compact _ _ => rfl
  | letE A v b ihA ihv ihb =>
      simp only [resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprAsWrittenWith mode hasNatLits params A with
      | declined _ => simp [hA] at h
      | rejected _ => simp [hA] at h
      | ok vA =>
          cases hv : resolveProjExprAsWrittenWith mode hasNatLits params v with
          | declined _ => simp [hA, hv] at h
          | rejected _ => simp [hA, hv] at h
          | ok vv =>
              cases hb : resolveProjExprAsWrittenWith mode hasNatLits params b with
              | declined _ => simp [hA, hv, hb] at h
              | rejected _ => simp [hA, hv, hb] at h
              | ok vb =>
                  simp [hA, hv, hb] at h; cases h
                  have h1 := ihA hA; have h2 := ihv hv; have h3 := ihb hb
                  cases mode with
                  | unary _ | compactNat _ =>
                      simp [LitMode.rawBoundOk, specNatLitsBounded, specNoStr] at h1 h2 h3 ⊢
                      exact ⟨⟨h1, h2⟩, h3⟩
                  | compact _ _ => rfl
  | proj tn i s ihs =>
      simp only [resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hs : resolveProjExprAsWrittenWith mode hasNatLits params s with
      | declined _ => simp [hs] at h
      | rejected _ => simp [hs] at h
      | ok vs =>
          simp [hs] at h; cases h
          cases mode <;> exact ihs (e := vs) hs
  | natVal n? =>
      simp only [resolveProjExprAsWrittenWith] at h
      by_cases hnat : hasNatLits
      · simp only [hnat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases mode with
        | unary bound =>
            cases n? with
            | none => cases h
            | some n =>
                by_cases hle : n ≤ bound
                · simp only [hle, ↓reduceIte] at h; cases h; simp [LitMode.rawBoundOk, specNatLitsBounded, hle]
                · simp only [hle, ↓reduceIte] at h; cases h
        | compactNat _ =>
            cases n? with
            | none => cases h
            | some n => cases h; rfl
        | compact _ _ =>
            cases n? with
            | none => cases h
            | some n => cases h; rfl
      · simp only [hnat, Bool.not_false, ↓reduceIte] at h; cases h
  | strVal s =>
      simp only [resolveProjExprAsWrittenWith] at h
      cases mode with
      | unary _ | compactNat _ => cases h
      | compact _ _ => rfl
  | unsupported _ => cases h

theorem resolveProjExprAsWritten_natBounded {hasNatLits : Bool} {params : List Lean.Name}
    {raw : RawProjExpr} {e : Spec.Expr}
    (h : resolveProjExprAsWritten hasNatLits params raw = .ok e) :
    specNatLitsBounded natLitUnaryBound e = true :=
  resolveProjExprAsWrittenWith_rawBoundOk (mode := .unary natLitUnaryBound) h

theorem resolveProjExprAsWritten_noLit_of_false {params : List Lean.Name}
    {raw : RawProjExpr} {e : Spec.Expr}
    (h : resolveProjExprAsWritten false params raw = .ok e) : specNoLit e = true := by
  induction raw generalizing e with
  | bvar _ => cases h; rfl
  | sort l =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith] at h
      cases hl : resolveLevel params l with
      | error _ => simp [hl] at h
      | ok vl => simp [hl] at h; cases h; rfl
  | const c ls =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith] at h
      cases hl : ls.mapM (resolveLevel params) with
      | error _ => simp [hl] at h
      | ok vls => simp [hl] at h; cases h; rfl
  | app f a ihf iha =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hf : resolveProjExprAsWritten false params f with
      | declined _ => simp [resolveProjExprAsWritten] at hf; simp [hf] at h
      | rejected _ => simp [resolveProjExprAsWritten] at hf; simp [hf] at h
      | ok vf =>
          cases ha : resolveProjExprAsWritten false params a with
          | declined _ => simp [resolveProjExprAsWritten] at hf ha; simp [hf, ha] at h
          | rejected _ => simp [resolveProjExprAsWritten] at hf ha; simp [hf, ha] at h
          | ok va =>
              have h1 := ihf hf; have h2 := iha ha
              simp [resolveProjExprAsWritten] at hf ha
              simp [hf, ha] at h; cases h
              simp [specNoLit, h1, h2]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprAsWritten false params A with
      | declined _ => simp [resolveProjExprAsWritten] at hA; simp [hA] at h
      | rejected _ => simp [resolveProjExprAsWritten] at hA; simp [hA] at h
      | ok vA =>
          cases hb : resolveProjExprAsWritten false params b with
          | declined _ => simp [resolveProjExprAsWritten] at hA hb; simp [hA, hb] at h
          | rejected _ => simp [resolveProjExprAsWritten] at hA hb; simp [hA, hb] at h
          | ok vb =>
              have h1 := ihA hA; have h2 := ihb hb
              simp [resolveProjExprAsWritten] at hA hb
              simp [hA, hb] at h; cases h
              simp [specNoLit, h1, h2]
  | letE A v b ihA ihv ihb =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprAsWritten false params A with
      | declined _ => simp [resolveProjExprAsWritten] at hA; simp [hA] at h
      | rejected _ => simp [resolveProjExprAsWritten] at hA; simp [hA] at h
      | ok vA =>
          cases hv : resolveProjExprAsWritten false params v with
          | declined _ => simp [resolveProjExprAsWritten] at hA hv; simp [hA, hv] at h
          | rejected _ => simp [resolveProjExprAsWritten] at hA hv; simp [hA, hv] at h
          | ok vv =>
              cases hb : resolveProjExprAsWritten false params b with
              | declined _ => simp [resolveProjExprAsWritten] at hA hv hb; simp [hA, hv, hb] at h
              | rejected _ => simp [resolveProjExprAsWritten] at hA hv hb; simp [hA, hv, hb] at h
              | ok vb =>
                  have h1 := ihA hA; have h2 := ihv hv; have h3 := ihb hb
                  simp [resolveProjExprAsWritten] at hA hv hb
                  simp [hA, hv, hb] at h; cases h
                  simp [specNoLit, h1, h2, h3]
  | proj tn i s ihs =>
      simp only [resolveProjExprAsWritten, resolveProjExprAsWrittenWith, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hs : resolveProjExprAsWritten false params s with
      | declined _ => simp [resolveProjExprAsWritten] at hs; simp [hs] at h
      | rejected _ => simp [resolveProjExprAsWritten] at hs; simp [hs] at h
      | ok vs =>
          have h1 := ihs (e := vs) hs
          simp [resolveProjExprAsWritten] at hs
          simp [hs] at h; cases h
          exact h1
  | natVal _ => simp [resolveProjExprAsWritten, resolveProjExprAsWrittenWith] at h
  | strVal _ => simp [resolveProjExprAsWritten, resolveProjExprAsWrittenWith] at h
  | unsupported _ => cases h

def resolveProjExprWithNat (hasNatLits : Bool) (params : List Lean.Name) :
    RawProjExpr → DecodeOutcome Spec.Expr
  | .bvar i => .ok (.bvar i)
  | .sort l =>
      match resolveLevel params l with
      | .ok vl => .ok (.sort vl)
      | .error e => .rejected e
  | .const c ls =>
      match ls.mapM (resolveLevel params) with
      | .ok vls => .ok (.const c vls)
      | .error e => .rejected e
  | .app f a => do
      let vf ← resolveProjExprWithNat hasNatLits params f
      let va ← resolveProjExprWithNat hasNatLits params a
      return .app vf va
  | .lam A b => do
      let vA ← resolveProjExprWithNat hasNatLits params A
      let vb ← resolveProjExprWithNat hasNatLits params b
      return .lam vA vb
  | .forallE A b => do
      let vA ← resolveProjExprWithNat hasNatLits params A
      let vb ← resolveProjExprWithNat hasNatLits params b
      return .forallE vA vb
  | .letE A v b => do
      let vA ← resolveProjExprWithNat hasNatLits params A
      let vv ← resolveProjExprWithNat hasNatLits params v
      let vb ← resolveProjExprWithNat hasNatLits params b
      return .letE vA vv vb
  | .proj tn i s => do
      let vs ← resolveProjExprWithNat hasNatLits params s
      return .proj tn i vs
  | .natVal n? =>
      if !hasNatLits then
        .declined "Nat literal requires admitted Nat inductive (Nat, Nat.zero, Nat.succ)"
      else
        match n? with
        | none => .declined s!"Nat literal too large for unary translation (n > {natLitUnaryBound})"
        | some n =>
          if n ≤ natLitUnaryBound then .ok (natLitSpecExpr n)
          else .declined s!"Nat literal too large for unary translation (n > {natLitUnaryBound})"
  | .strVal _ => .declined "unsupported expression constructor 'strVal'"
  | .unsupported k => .declined s!"unsupported expression constructor '{k}'"

def resolveProjExpr (params : List Lean.Name) : RawProjExpr → DecodeOutcome Spec.Expr :=
  resolveProjExprWithNat false params

theorem resolveProjExprWithNat_noLit {hasNatLits : Bool} {params : List Lean.Name}
    {raw : RawProjExpr} {e : Spec.Expr}
    (h : resolveProjExprWithNat hasNatLits params raw = .ok e) : specNoLit e = true := by
  induction raw generalizing e with
  | bvar _ => cases h; rfl
  | sort l =>
      simp only [resolveProjExprWithNat] at h
      cases hl : resolveLevel params l with
      | error _ => simp [hl] at h
      | ok vl => simp [hl] at h; cases h; rfl
  | const c ls =>
      simp only [resolveProjExprWithNat] at h
      cases hl : ls.mapM (resolveLevel params) with
      | error _ => simp [hl] at h
      | ok vls => simp [hl] at h; cases h; rfl
  | app f a ihf iha =>
      simp only [resolveProjExprWithNat, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hf : resolveProjExprWithNat hasNatLits params f with
      | declined _ => simp [hf] at h
      | rejected _ => simp [hf] at h
      | ok vf =>
          cases ha : resolveProjExprWithNat hasNatLits params a with
          | declined _ => simp [hf, ha] at h
          | rejected _ => simp [hf, ha] at h
          | ok va =>
              simp [hf, ha] at h; cases h
              simp [specNoLit, ihf hf, iha ha]
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [resolveProjExprWithNat, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprWithNat hasNatLits params A with
      | declined _ => simp [hA] at h
      | rejected _ => simp [hA] at h
      | ok vA =>
          cases hb : resolveProjExprWithNat hasNatLits params b with
          | declined _ => simp [hA, hb] at h
          | rejected _ => simp [hA, hb] at h
          | ok vb =>
              simp [hA, hb] at h; cases h
              simp [specNoLit, ihA hA, ihb hb]
  | letE A v b ihA ihv ihb =>
      simp only [resolveProjExprWithNat, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hA : resolveProjExprWithNat hasNatLits params A with
      | declined _ => simp [hA] at h
      | rejected _ => simp [hA] at h
      | ok vA =>
          cases hv : resolveProjExprWithNat hasNatLits params v with
          | declined _ => simp [hA, hv] at h
          | rejected _ => simp [hA, hv] at h
          | ok vv =>
              cases hb : resolveProjExprWithNat hasNatLits params b with
              | declined _ => simp [hA, hv, hb] at h
              | rejected _ => simp [hA, hv, hb] at h
              | ok vb =>
                  simp [hA, hv, hb] at h; cases h
                  simp [specNoLit, ihA hA, ihv hv, ihb hb]
  | proj tn i s ihs =>
      simp only [resolveProjExprWithNat, Bind.bind, DecodeOutcome.bind, Pure.pure] at h
      cases hs : resolveProjExprWithNat hasNatLits params s with
      | declined _ => simp [hs] at h
      | rejected _ => simp [hs] at h
      | ok vs =>
          simp [hs] at h; cases h
          exact ihs (e := vs) hs
  | natVal n? =>
      simp only [resolveProjExprWithNat] at h
      by_cases hnat : hasNatLits
      · simp only [hnat, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        cases n? with
        | none => cases h
        | some n =>
            by_cases hle : n ≤ natLitUnaryBound
            · simp only [hle, ↓reduceIte] at h
              cases h
              exact specNoLit_of_noLetLit (natLitSpecExpr_noLetLit n)
            · simp only [hle, ↓reduceIte] at h
              cases h
      · simp only [hnat, Bool.not_false, ↓reduceIte] at h
        cases h
  | strVal _ => cases h
  | unsupported _ => cases h

theorem resolveProjExpr_noLit {params : List Lean.Name} {raw : RawProjExpr} {e : Spec.Expr}
    (h : resolveProjExpr params raw = .ok e) : specNoLit e = true :=
  resolveProjExprWithNat_noLit h

theorem resolveProjExprWithNat_eq_expandNatLits (hasNatLits : Bool) (params : List Lean.Name)
    (raw : RawProjExpr) :
    resolveProjExprWithNat hasNatLits params raw =
      match resolveProjExprAsWritten hasNatLits params raw with
      | .ok e => .ok (expandNatLits e)
      | .declined r => .declined r
      | .rejected r => .rejected r := by
  induction raw with
  | bvar _ => rfl
  | sort l =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith]
      cases resolveLevel params l <;> rfl
  | const c ls =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith]
      cases ls.mapM (resolveLevel params) <;> rfl
  | app f a ihf iha =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith,
        Bind.bind, DecodeOutcome.bind, Pure.pure, ihf, iha]
      cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params f <;>
        cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params a <;> rfl
  | lam A b ihA ihb | forallE A b ihA ihb =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith,
        Bind.bind, DecodeOutcome.bind, Pure.pure, ihA, ihb]
      cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params A <;>
        cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params b <;> rfl
  | letE A v b ihA ihv ihb =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith,
        Bind.bind, DecodeOutcome.bind, Pure.pure, ihA, ihv, ihb]
      cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params A <;>
        cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params v <;>
        cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params b <;> rfl
  | proj tn i s ihs =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith,
        Bind.bind, DecodeOutcome.bind, Pure.pure, ihs]
      cases resolveProjExprAsWrittenWith (.unary natLitUnaryBound) hasNatLits params s <;> rfl
  | natVal n? =>
      simp only [resolveProjExprWithNat, resolveProjExprAsWritten, resolveProjExprAsWrittenWith]
      by_cases hnat : hasNatLits
      · simp only [hnat, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        cases n? with
        | none => rfl
        | some n =>
            by_cases hle : n ≤ natLitUnaryBound <;> simp [hle, expandNatLits]
      · simp [hnat]
  | strVal _ => rfl
  | unsupported _ => rfl

structure ArenaProjTheoremM (mode : LitMode) where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  value : Spec.Expr
  typeClosed : type.ClosedN 0
  valueClosed : value.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  valueLevelWF : value.LevelWF levelParams.length
  typeNoLetLit : mode.targetOk type = true
  valueNoLetLit : mode.targetOk value = true
  rawType : SpecRawExprM mode levelParams.length type :=
    SpecRawExprM.ofTargetOk typeClosed typeLevelWF typeNoLetLit
  rawValue : SpecRawExprM mode levelParams.length value :=
    SpecRawExprM.ofTargetOk valueClosed valueLevelWF valueNoLetLit

abbrev ArenaProjTheorem := ArenaProjTheoremM (.unary natLitUnaryBound)

structure ArenaProjDefM (mode : LitMode) where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  value : Spec.Expr
  typeClosed : type.ClosedN 0
  valueClosed : value.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  valueLevelWF : value.LevelWF levelParams.length
  typeNoLetLit : mode.targetOk type = true
  valueNoLetLit : mode.targetOk value = true
  rawType : SpecRawExprM mode levelParams.length type :=
    SpecRawExprM.ofTargetOk typeClosed typeLevelWF typeNoLetLit
  rawValue : SpecRawExprM mode levelParams.length value :=
    SpecRawExprM.ofTargetOk valueClosed valueLevelWF valueNoLetLit
  isOpaque : Bool := false
  hints : DefHints := .regular 0

abbrev ArenaProjDef := ArenaProjDefM (.unary natLitUnaryBound)

structure ArenaProjAxiomM (mode : LitMode) where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  typeClosed : type.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  typeNoLetLit : mode.targetOk type = true
  rawType : SpecRawExprM mode levelParams.length type :=
    SpecRawExprM.ofTargetOk typeClosed typeLevelWF typeNoLetLit

abbrev ArenaProjAxiom := ArenaProjAxiomM (.unary natLitUnaryBound)

/-! ## Native `Spec.Expr` inductive block representation (supports `.proj`, `.natVal`, `.strVal`) -/

/-- Exported inductive type claim over `Spec.Expr` (preserving `.proj`, `.lit (.natVal _)`,
and `.lit (.strVal _)` in compact modes). -/
structure SpecInductTypeClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  typeClosed : type.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  numParams : Nat
  numIndices : Nat
  numNested : Nat
  all : List Lean.Name
  ctors : List Lean.Name
  isRec : Bool
  isReflexive : Bool
  isUnsafe : Bool

/-- Exported constructor claim over `Spec.Expr`. -/
structure SpecCtorClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  typeClosed : type.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  induct : Lean.Name
  cidx : Nat
  numParams : Nat
  numFields : Nat
  isUnsafe : Bool

/-- Exported recursor computation rule claim over `Spec.Expr`.
Never used as input to block construction; compared exactly against `Spec.Block.recRules`. -/
structure SpecRecRuleClaim where
  ctor : Lean.Name
  nfields : Nat
  rhs : Spec.Expr
  rhsClosed : rhs.ClosedN 0

/-- Exported recursor claim over `Spec.Expr`.
Never used as input to block construction; compared exactly against `Spec.Block.recInfo`. -/
structure SpecRecClaim where
  name : Lean.Name
  levelParams : List Lean.Name
  type : Spec.Expr
  typeClosed : type.ClosedN 0
  typeLevelWF : type.LevelWF levelParams.length
  all : List Lean.Name
  numParams : Nat
  numIndices : Nat
  numMotives : Nat
  numMinors : Nat
  rules : List SpecRecRuleClaim
  k : Bool
  isUnsafe : Bool

/-- Source-only view of a `Spec.Expr` inductive block strictly matching `Lean.Declaration.inductDecl`
(omits exported `recs`, `rules`, `k`, `isRec`, `isReflexive`, `numNested`, `cidx`, `numFields`, `numIndices`). -/
structure SpecInductSource where
  levelParams : List Lean.Name
  numParams : Nat
  isUnsafe : Bool
  types : List (Lean.Name × Spec.Expr)
  ctors : List (Lean.Name × Lean.Name × Spec.Expr)

/-- Complete decoded `"inductive"` NDJSON record over `Spec.Expr`. -/
structure SpecInductBlock where
  types : List SpecInductTypeClaim
  ctors : List SpecCtorClaim
  recs : List SpecRecClaim
  typesNonEmpty : types ≠ []

namespace SpecInductBlock

def headType (b : SpecInductBlock) : SpecInductTypeClaim :=
  match b.types, b.typesNonEmpty with
  | t :: _, _ => t

def primaryName (b : SpecInductBlock) : Lean.Name :=
  b.headType.name

def source (b : SpecInductBlock) : SpecInductSource :=
  let t0 := b.headType
  { levelParams := t0.levelParams
    numParams := t0.numParams
    isUnsafe := b.types.any (·.isUnsafe) || b.ctors.any (·.isUnsafe) || b.recs.any (·.isUnsafe)
    types := b.types.map fun t => (t.name, t.type)
    ctors := b.ctors.map fun c => (c.name, c.induct, c.type) }

def allExportedNames (b : SpecInductBlock) : List Lean.Name :=
  b.types.map (·.name) ++ b.ctors.map (·.name) ++ b.recs.map (·.name)

def hasProj (b : SpecInductBlock) : Bool :=
  b.types.any (fun t => specHasProj t.type) ||
  b.ctors.any (fun c => specHasProj c.type) ||
  b.recs.any (fun r => specHasProj r.type || r.rules.any (fun ru => specHasProj ru.rhs))

/-- Exact structural predicate checking that an exported `SpecInductBlock` is Lean Prelude's
`Nat : Type 0` with constructors `Nat.zero : Nat` and `Nat.succ : Nat → Nat`. -/
def isNatInductBlock (b : SpecInductBlock) : Bool :=
  match b.types, b.ctors, b.recs with
  | [t], [cZero, cSucc], [r] =>
      let tTypeOk := match t.type with | .sort (.succ .zero) => true | _ => false
      let zTypeOk := match cZero.type with | .const n [] => n == natLitTypeName | _ => false
      let sTypeOk := match cSucc.type with
        | .forallE (.const n1 []) (.const n2 []) => n1 == natLitTypeName && n2 == natLitTypeName
        | _ => false
      t.name == natLitTypeName &&
      t.levelParams.isEmpty &&
      tTypeOk &&
      t.numParams == 0 && t.numIndices == 0 && t.numNested == 0 &&
      t.all == [natLitTypeName] &&
      t.ctors == [natLitZeroName, natLitSuccName] &&
      t.isRec == true && t.isReflexive == false && t.isUnsafe == false &&
      cZero.name == natLitZeroName &&
      cZero.induct == natLitTypeName &&
      cZero.levelParams.isEmpty &&
      cZero.cidx == 0 && cZero.numParams == 0 && cZero.numFields == 0 &&
      cZero.isUnsafe == false &&
      zTypeOk &&
      cSucc.name == natLitSuccName &&
      cSucc.induct == natLitTypeName &&
      cSucc.levelParams.isEmpty &&
      cSucc.cidx == 1 && cSucc.numParams == 0 && cSucc.numFields == 1 &&
      cSucc.isUnsafe == false &&
      sTypeOk &&
      r.name == natLitRecName &&
      r.isUnsafe == false &&
      r.rules.length == 2
  | _, _, _ => false

end SpecInductBlock

inductive ArenaProjDeclM (mode : LitMode) where
  | thm (d : ArenaProjTheoremM mode)
  | defn (d : ArenaProjDefM mode)
  | axm (d : ArenaProjAxiomM mode)
  | induct (b : SpecInductBlock)
  | quot (q : ArenaQuot)

abbrev ArenaProjDecl := ArenaProjDeclM (.unary natLitUnaryBound)

namespace ArenaProjDeclM

def name {mode : LitMode} : ArenaProjDeclM mode → Lean.Name
  | .thm d => d.name
  | .defn d => d.name
  | .axm d => d.name
  | .induct b => b.primaryName
  | .quot q => q.typeRec.name

def levelParams {mode : LitMode} : ArenaProjDeclM mode → List Lean.Name
  | .thm d => d.levelParams
  | .defn d => d.levelParams
  | .axm d => d.levelParams
  | .induct b => b.headType.levelParams
  | .quot q => q.typeRec.levelParams

def type {mode : LitMode} : ArenaProjDeclM mode → Spec.Expr
  | .thm d => d.type
  | .defn d => d.type
  | .axm d => d.type
  | .induct b => b.headType.type
  | .quot q => Spec.ofV q.typeRec.type

def value? {mode : LitMode} : ArenaProjDeclM mode → Option Spec.Expr
  | .thm d => some d.value
  | .defn d => some d.value
  | .axm _ => none
  | .induct _ => none
  | .quot _ => none

def hasProj {mode : LitMode} : ArenaProjDeclM mode → Bool
  | .thm d => specHasProj d.rawType.expr || specHasProj d.rawValue.expr
  | .defn d => specHasProj d.rawType.expr || specHasProj d.rawValue.expr
  | .axm d => specHasProj d.rawType.expr
  | .induct b => b.hasProj
  | .quot _ => false

/-- Ordered syntactic `letE` typing obligations of a decoded `ArenaProjDeclM mode`. -/
def letObligations {mode : LitMode} : ArenaProjDeclM mode → List (ProjLetObligationM mode)
  | .thm d =>
      collectSpecLetObligationsM mode d.levelParams.length [] trivial trivial trivial
        d.rawType.expr d.rawType.closed d.rawType.levelWF d.rawType.noLit ++
      collectSpecLetObligationsM mode d.levelParams.length [] trivial trivial trivial
        d.rawValue.expr d.rawValue.closed d.rawValue.levelWF d.rawValue.noLit
  | .defn d =>
      collectSpecLetObligationsM mode d.levelParams.length [] trivial trivial trivial
        d.rawType.expr d.rawType.closed d.rawType.levelWF d.rawType.noLit ++
      collectSpecLetObligationsM mode d.levelParams.length [] trivial trivial trivial
        d.rawValue.expr d.rawValue.closed d.rawValue.levelWF d.rawValue.noLit
  | .axm d =>
      collectSpecLetObligationsM mode d.levelParams.length [] trivial trivial trivial
        d.rawType.expr d.rawType.closed d.rawType.levelWF d.rawType.noLit
  | .induct _ => []
  | .quot _ => []

def isQuot {mode : LitMode} : ArenaProjDeclM mode → Bool
  | .quot _ => true
  | _ => false

/-- True iff any as-written expression in `d` mentions a `Nat` literal (`.lit (.natVal _)`). -/
def usesAsWrittenNatLit {mode : LitMode} : ArenaProjDeclM mode → Bool
  | .thm d => !specNoNatLit d.rawType.asWritten || !specNoNatLit d.rawValue.asWritten
  | .defn d => !specNoNatLit d.rawType.asWritten || !specNoNatLit d.rawValue.asWritten
  | .axm d => !specNoNatLit d.rawType.asWritten
  | .induct _ => false
  | .quot _ => false

/-- True iff any as-written expression in `d` contains a `letE` binding. -/
def hasAsWrittenLet {mode : LitMode} : ArenaProjDeclM mode → Bool
  | .thm d => !specNoLet d.rawType.asWritten || !specNoLet d.rawValue.asWritten
  | .defn d => !specNoLet d.rawType.asWritten || !specNoLet d.rawValue.asWritten
  | .axm d => !specNoLet d.rawType.asWritten
  | .induct _ => false
  | .quot _ => false

end ArenaProjDeclM

/-- Every declaration using an as-written `natVal` literal is preceded by a `Nat` inductive block
(`isNatInductBlock = true`). -/
def ProjDeclsNatLitLicensed {mode : LitMode} : List (ArenaProjDeclM mode) → Bool → Prop
  | [], _ => True
  | d :: rest, hasNat =>
      (d.usesAsWrittenNatLit = true → hasNat = true) ∧
      ProjDeclsNatLitLicensed rest
        (match d with | .induct b => hasNat || b.isNatInductBlock | _ => hasNat)

/-- Whether a prefix of decoded declarations contains a `Nat` inductive block. -/
def projDeclsHasNat {mode : LitMode} : List (ArenaProjDeclM mode) → Bool
  | [] => false
  | .induct b :: rest => b.isNatInductBlock || projDeclsHasNat rest
  | _ :: rest => projDeclsHasNat rest

theorem projDeclsHasNat_append {mode : LitMode} (xs ys : List (ArenaProjDeclM mode)) :
    projDeclsHasNat (xs ++ ys) = (projDeclsHasNat xs || projDeclsHasNat ys) := by
  induction xs with
  | nil => simp [projDeclsHasNat]
  | cons d rest ih =>
      cases d <;> simp [projDeclsHasNat, ih, Bool.or_assoc]

theorem projDeclsNatLitLicensed_append {mode : LitMode} {xs ys : List (ArenaProjDeclM mode)} {b : Bool}
    (hxs : ProjDeclsNatLitLicensed xs b)
    (hys : ProjDeclsNatLitLicensed ys (b || projDeclsHasNat xs)) :
    ProjDeclsNatLitLicensed (xs ++ ys) b := by
  induction xs generalizing b with
  | nil => simpa [projDeclsHasNat] using hys
  | cons d rest ih =>
      obtain ⟨hd, hrest⟩ := hxs
      refine ⟨hd, ih hrest ?_⟩
      cases d with
      | induct blk =>
          simpa [projDeclsHasNat, Bool.or_assoc] using hys
      | thm _ | defn _ | axm _ | quot _ =>
          simpa [projDeclsHasNat] using hys

structure DecodedProjExportM (mode : LitMode) where
  metaInfo : MetaInfo
  decls : List (ArenaProjDeclM mode)
  usesProj : Bool

abbrev DecodedProjExport := DecodedProjExportM (.unary natLitUnaryBound)

/-! ## NDJSON decoder state and line parser -/

structure ProjDecodeState where
  names : IndexTable Lean.Name := IndexTable.initWithZero .anonymous
  levels : IndexTable RawLevel := IndexTable.initWithZero .zero
  exprs : IndexTable RawProjExpr := {}
  exprSizes : IndexTable Nat := {}
  seenDecls : List Lean.Name := []
  hasNatLits : Bool := false
  quotBuf : QuotBuffer := {}
  hasMeta : Bool := false
  metaInfo : MetaInfo := {}
  lineNo : Nat := 0
  /-- A declaration is declined if its type or its value has more nodes than this, written out as a tree
  or with its `let` values put in. Types, constructors and recursors of a block have the fixed limit
  `maxDecodedTreeNodes`. -/
  limit : Nat := maxDecodedTreeNodes
  deriving Inhabited

def pLookupName (st : ProjDecodeState) (idx : Nat) : Except String Lean.Name :=
  match st.names.get? idx with
  | some n => .ok n
  | none => .error s!"undefined name index {idx}"

def pLookupLevel (st : ProjDecodeState) (idx : Nat) : Except String RawLevel :=
  match st.levels.get? idx with
  | some l => .ok l
  | none => .error s!"undefined level index {idx}"

def pLookupExpr (st : ProjDecodeState) (idx : Nat) : Except String RawProjExpr :=
  match st.exprs.get? idx with
  | some e => .ok e
  | none => .error s!"undefined expression index {idx}"

def pLookupExprWithSize (st : ProjDecodeState) (idx : Nat) : Except String (RawProjExpr × Nat) :=
  match st.exprs.get? idx with
  | some e => .ok (e, (st.exprSizes.get? idx).getD 1)
  | none => .error s!"undefined expression index {idx}"

def pDecodeNameList (st : ProjDecodeState) (v : JVal) : Except String (List Lean.Name) := do
  let xs ← expectArr v
  let mut acc : Array Lean.Name := Array.emptyWithCapacity xs.size
  for item in xs do
    acc := acc.push (← pLookupName st (← expectNat item))
  return acc.toList

def pDecodeLevelList (st : ProjDecodeState) (v : JVal) : Except String (List RawLevel) := do
  let xs ← expectArr v
  let mut acc : Array RawLevel := Array.emptyWithCapacity xs.size
  for item in xs do
    acc := acc.push (← pLookupLevel st (← expectNat item))
  return acc.toList

def rawProjToCore : RawProjExpr → RawExpr
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .const c ls => .const c ls
  | .app f a => .app (rawProjToCore f) (rawProjToCore a)
  | .lam A b => .lam (rawProjToCore A) (rawProjToCore b)
  | .forallE A b => .forallE (rawProjToCore A) (rawProjToCore b)
  | .letE A v b => .letE (rawProjToCore A) (rawProjToCore v) (rawProjToCore b)
  | .proj _ _ _ => .unsupported "proj inside inductive declaration"
  | .natVal n? => .natVal n?
  | .strVal _ => .unsupported "strVal inside inductive declaration"
  | .unsupported k => .unsupported k

def decodeCoreClosedNoLetWithNat (hasNatLits : Bool) (levelParams : List Lean.Name)
    (raw : RawProjExpr) (label : String) :
    DecodeOutcome (Σ e : VExpr, PLift (e.ClosedN 0) × ArenaRawExpr e) :=
  decodeClosedNoLetWithNat hasNatLits levelParams (rawProjToCore raw) label

def decodeCoreClosedNoLet (levelParams : List Lean.Name) (raw : RawProjExpr) (label : String) :
    DecodeOutcome (Σ e : VExpr, PLift (e.ClosedN 0) × ArenaRawExpr e) :=
  decodeCoreClosedNoLetWithNat false levelParams raw label

def decodeSpecInductExprWith (mode : LitMode) (hasNatLits : Bool)
    (levelParams : List Lean.Name) (raw : RawProjExpr) (label : String) :
    DecodeOutcome (Σ e : Spec.Expr, PLift (e.ClosedN 0 ∧ e.LevelWF levelParams.length)) :=
  match resolveProjExprAsWrittenWith mode hasNatLits levelParams raw with
  | .declined r => .declined r
  | .rejected e => .rejected e
  | .ok aw =>
      if hcl : specClosedN 0 aw = true then
        if hlw : specLevelWF levelParams.length aw = true then
          let lowered := mode.lowerLits aw
          have hCl : lowered.ClosedN 0 := mode.lowerLits_closedN ((specClosedN_iff 0 aw).mp hcl)
          have hLw : lowered.LevelWF levelParams.length :=
            mode.lowerLits_levelWF ((specLevelWF_iff levelParams.length aw).mp hlw)
          .ok ⟨lowered, ⟨hCl, hLw⟩⟩
        else .rejected s!"{label} has out-of-scope universe parameter"
      else .rejected s!"{label} has loose bound variable"

def pDecodeInductTypeClaim (mode : LitMode) (st : ProjDecodeState) (v : JVal) :
    DecodeOutcome SpecInductTypeClaim :=
  match (do
    let tfs ← expectObj v
    checkExactKeys tfs 11
    let name ← pLookupName st (← expectNat (← reqField tfs "name"))
    let levelParams ← pDecodeNameList st (← reqField tfs "levelParams")
    let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField tfs "type"))
    let numParams ← expectNat (← reqField tfs "numParams")
    let numIndices ← expectNat (← reqField tfs "numIndices")
    let numNested ← expectNat (← reqField tfs "numNested")
    let all ← pDecodeNameList st (← reqField tfs "all")
    let ctors ← pDecodeNameList st (← reqField tfs "ctors")
    let isRec ← expectBool (← reqField tfs "isRec")
    let isReflexive ← expectBool (← reqField tfs "isReflexive")
    let isUnsafe ← expectBool (← reqField tfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in inductive type '{name}'"
    pure (name, levelParams, rawType, tySz, numParams, numIndices, numNested, all, ctors,
      isRec, isReflexive, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, numParams, numIndices, numNested, all, ctors,
      isRec, isReflexive, isUnsafe) =>
    if isUnsafe then .declined s!"unsupported unsafe inductive type '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in inductive type '{name}'"
    else
      match decodeSpecInductExprWith mode st.hasNatLits levelParams rawType s!"inductive type '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl, hlw⟩⟩ =>
        .ok { name, levelParams, type := ty, typeClosed := hcl, typeLevelWF := hlw,
              numParams, numIndices, numNested, all, ctors, isRec, isReflexive, isUnsafe }

def pDecodeCtorClaim (mode : LitMode) (st : ProjDecodeState) (v : JVal) :
    DecodeOutcome SpecCtorClaim :=
  match (do
    let cfs ← expectObj v
    checkExactKeys cfs 8
    let name ← pLookupName st (← expectNat (← reqField cfs "name"))
    let levelParams ← pDecodeNameList st (← reqField cfs "levelParams")
    let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField cfs "type"))
    let induct ← pLookupName st (← expectNat (← reqField cfs "induct"))
    let cidx ← expectNat (← reqField cfs "cidx")
    let numParams ← expectNat (← reqField cfs "numParams")
    let numFields ← expectNat (← reqField cfs "numFields")
    let isUnsafe ← expectBool (← reqField cfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in constructor '{name}'"
    pure (name, levelParams, rawType, tySz, induct, cidx, numParams, numFields, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, induct, cidx, numParams, numFields, isUnsafe) =>
    if isUnsafe then .declined s!"unsupported unsafe constructor '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in constructor '{name}'"
    else
      match decodeSpecInductExprWith mode st.hasNatLits levelParams rawType s!"constructor '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl, hlw⟩⟩ =>
        .ok { name, levelParams, type := ty, typeClosed := hcl, typeLevelWF := hlw,
              induct, cidx, numParams, numFields, isUnsafe }

def pDecodeRecRuleClaim (mode : LitMode) (st : ProjDecodeState) (recLps : List Lean.Name)
    (recName : Lean.Name) (v : JVal) : DecodeOutcome SpecRecRuleClaim :=
  match (do
    let rfs ← expectObj v
    checkExactKeys rfs 3
    let ctor ← pLookupName st (← expectNat (← reqField rfs "ctor"))
    let nfields ← expectNat (← reqField rfs "nfields")
    let (rawRhs, rhsSz) ← pLookupExprWithSize st (← expectNat (← reqField rfs "rhs"))
    pure (ctor, nfields, rawRhs, rhsSz)) with
  | .error e => .rejected e
  | .ok (ctor, nfields, rawRhs, rhsSz) =>
    if rhsSz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in recursor rule '{recName}'/'{ctor}'"
    else
      match decodeSpecInductExprWith mode st.hasNatLits recLps rawRhs s!"recursor rule '{recName}'/'{ctor}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨rhs, ⟨hcl, _⟩⟩ =>
        .ok { ctor, nfields, rhs, rhsClosed := hcl }

def pDecodeRecClaim (mode : LitMode) (st : ProjDecodeState) (v : JVal) :
    DecodeOutcome SpecRecClaim :=
  match (do
    let rfs ← expectObj v
    checkExactKeys rfs 11
    let name ← pLookupName st (← expectNat (← reqField rfs "name"))
    let levelParams ← pDecodeNameList st (← reqField rfs "levelParams")
    let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField rfs "type"))
    let all ← pDecodeNameList st (← reqField rfs "all")
    let numParams ← expectNat (← reqField rfs "numParams")
    let numIndices ← expectNat (← reqField rfs "numIndices")
    let numMotives ← expectNat (← reqField rfs "numMotives")
    let numMinors ← expectNat (← reqField rfs "numMinors")
    let rawRules ← expectArr (← reqField rfs "rules")
    let k ← expectBool (← reqField rfs "k")
    let isUnsafe ← expectBool (← reqField rfs "isUnsafe")
    if hasDuplicateNames levelParams then
      .error s!"duplicate universe parameter in recursor '{name}'"
    pure (name, levelParams, rawType, tySz, all, numParams, numIndices, numMotives, numMinors,
      rawRules, k, isUnsafe)) with
  | .error e => .rejected e
  | .ok (name, levelParams, rawType, tySz, all, numParams, numIndices, numMotives, numMinors,
      rawRules, k, isUnsafe) =>
    if isUnsafe then .declined s!"unsupported unsafe recursor '{name}'"
    else if tySz > maxDecodedTreeNodes then
      .declined s!"expression tree size exceeds limit ({maxDecodedTreeNodes} nodes) in recursor '{name}'"
    else
      match decodeSpecInductExprWith mode st.hasNatLits levelParams rawType s!"recursor '{name}'" with
      | .declined r => .declined r
      | .rejected e => .rejected e
      | .ok ⟨ty, ⟨hcl, hlw⟩⟩ =>
        match mapDecodeOutcome (pDecodeRecRuleClaim mode st levelParams name) rawRules.toList with
        | .declined r => .declined r
        | .rejected e => .rejected e
        | .ok rules =>
          .ok { name, levelParams, type := ty, typeClosed := hcl, typeLevelWF := hlw,
                all, numParams, numIndices, numMotives, numMinors, rules, k, isUnsafe }

/-- Decode one record. A safe definition and an opaque constant are declarations of their own, whatever
their `all` list says: the kernel checks each alone, and the list only tells which were written
together. A block that is really mutual is `partial` or `unsafe`, and is declined. -/
def decodeProjRecordWith (mode : LitMode) (st : ProjDecodeState) (val : JVal) :
    DecodeOutcome (ProjDecodeState × Option (ArenaProjDeclM mode)) :=
  match expectObj val with
  | .error e => .rejected e
  | .ok fs =>
    if let some mv := JVal.getField? fs "meta" then
      if st.lineNo != 1 then .rejected "a meta record after the first line"
      else if fs.size != 1 then .rejected "unexpected keys alongside meta"
      else
        match mv with
        | .obj mfs =>
          match JVal.getField? mfs "format" with
          | some (.obj ffs) =>
            match strField? ffs "version" with
            | some v =>
              if !isSemver v then .rejected "malformed meta.format.version"
              else if v != "3.1.0" then
                .declined s!"unsupported lean4export NDJSON format version '{v}' (expected 3.1.0)"
              else if mfs.size == 3 && strFieldsExactly (some (.obj ffs)) ["version"] &&
                  strFieldsExactly (JVal.getField? mfs "exporter") ["name", "version"] &&
                  strFieldsExactly (JVal.getField? mfs "lean") ["githash", "version"] then
                let leanVer := match JVal.getField? mfs "lean" with
                  | some (.obj lfs) => (strField? lfs "version").getD ""
                  | _ => ""
                let expNm := match JVal.getField? mfs "exporter" with
                  | some (.obj efs) => (strField? efs "name").getD ""
                  | _ => ""
                .ok ({ st with
                  hasMeta := true,
                  metaInfo := { formatVersion := v, leanVersion := leanVer, exporterName := expNm }
                }, none)
              else .rejected "malformed meta record"
            | none => .rejected "malformed meta.format.version"
          | _ => .rejected "malformed meta.format.version"
        | _ => .rejected "malformed meta record"
    else if !st.hasMeta then
      .rejected "export does not begin with its meta record"
    else if let some inV := JVal.getField? fs "in" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat inV
        if idx ≥ 2 ^ 64 then .error "name index >= 2^64"
        let nm ←
          if let some strV := JVal.getField? fs "str" then
            let sfs ← expectObj strV
            checkExactKeys sfs 2
            let pre ← pLookupName st (← expectNat (← reqField sfs "pre"))
            let s ← expectStr (← reqField sfs "str")
            if s.any (· == '\x00') then .error "NUL inside a name component"
            pure (Lean.Name.str pre s)
          else if let some numV := JVal.getField? fs "num" then
            let nfs ← expectObj numV
            checkExactKeys nfs 2
            let pre ← pLookupName st (← expectNat (← reqField nfs "pre"))
            let i ← expectNat (← reqField nfs "i")
            pure (Lean.Name.num pre i)
          else .error "name record missing 'str' or 'num'"
        let names' ← st.names.insertFresh idx nm
        pure ({ st with names := names' }, (none : Option (ArenaProjDeclM mode)))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some ilV := JVal.getField? fs "il" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat ilV
        if idx ≥ 2 ^ 64 then .error "level index >= 2^64"
        let lvl : RawLevel ←
          if let some sv := JVal.getField? fs "succ" then
            pure (RawLevel.succ (← pLookupLevel st (← expectNat sv)))
          else if let some mv := JVal.getField? fs "max" then
            let arr ← expectArr mv
            if arr.size != 2 then .error "level 'max' requires 2 elements"
            else pure (RawLevel.max (← pLookupLevel st (← expectNat arr[0]!))
                            (← pLookupLevel st (← expectNat arr[1]!)))
          else if let some imv := JVal.getField? fs "imax" then
            let arr ← expectArr imv
            if arr.size != 2 then .error "level 'imax' requires 2 elements"
            else pure (RawLevel.imax (← pLookupLevel st (← expectNat arr[0]!))
                             (← pLookupLevel st (← expectNat arr[1]!)))
          else if let some pv := JVal.getField? fs "param" then
            pure (RawLevel.param (← pLookupName st (← expectNat pv)))
          else .error "level record missing 'succ'/'max'/'imax'/'param'"
        let lvls' ← st.levels.insertFresh idx lvl
        pure ({ st with levels := lvls' }, (none : Option (ArenaProjDeclM mode)))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some ieV := JVal.getField? fs "ie" then
      match (do
        checkExactKeys fs 2
        let idx ← expectNat ieV
        if idx ≥ 2 ^ 64 then .error "expression index >= 2^64"
        let (expr, sz) : RawProjExpr × Nat ←
          if let some bv := JVal.getField? fs "bvar" then
            let i ← expectNat bv
            if i > 1048574 then .error "invalid bvar index"
            pure (RawProjExpr.bvar i, 1)
          else if let some sv := JVal.getField? fs "sort" then
            pure (RawProjExpr.sort (← pLookupLevel st (← expectNat sv)), 1)
          else if let some cv := JVal.getField? fs "const" then
            let cfs ← expectObj cv
            checkExactKeys cfs 2
            let nm ← pLookupName st (← expectNat (← reqField cfs "name"))
            let us ← pDecodeLevelList st (← reqField cfs "us")
            pure (RawProjExpr.const nm us, 1)
          else if let some av := JVal.getField? fs "app" then
            let afs ← expectObj av
            checkExactKeys afs 2
            let (fn, sFn) ← pLookupExprWithSize st (← expectNat (← reqField afs "fn"))
            let (arg, sArg) ← pLookupExprWithSize st (← expectNat (← reqField afs "arg"))
            pure (RawProjExpr.app fn arg, min (st.limit + 1) (sFn + sArg + 1))
          else if let some lv := JVal.getField? fs "lam" then
            let lfs ← expectObj lv
            checkExactKeys lfs 4
            let _ ← pLookupName st (← expectNat (← reqField lfs "name"))
            let (ty, sTy) ← pLookupExprWithSize st (← expectNat (← reqField lfs "type"))
            let (body, sBody) ← pLookupExprWithSize st (← expectNat (← reqField lfs "body"))
            checkBinderInfo (← reqField lfs "binderInfo")
            pure (RawProjExpr.lam ty body, min (st.limit + 1) (sTy + sBody + 1))
          else if let some fv := JVal.getField? fs "forallE" then
            let ffs ← expectObj fv
            checkExactKeys ffs 4
            let _ ← pLookupName st (← expectNat (← reqField ffs "name"))
            let (ty, sTy) ← pLookupExprWithSize st (← expectNat (← reqField ffs "type"))
            let (body, sBody) ← pLookupExprWithSize st (← expectNat (← reqField ffs "body"))
            checkBinderInfo (← reqField ffs "binderInfo")
            pure (RawProjExpr.forallE ty body, min (st.limit + 1) (sTy + sBody + 1))
          else if let some mdV := JVal.getField? fs "mdata" then
            let mfs ← expectObj mdV
            checkExactKeys mfs 2
            let _ ← expectObj (← reqField mfs "data")
            pLookupExprWithSize st (← expectNat (← reqField mfs "expr"))
          else if let some pv := JVal.getField? fs "proj" then
            let pfs ← expectObj pv
            checkExactKeys pfs 3
            let tn ← pLookupName st (← expectNat (← reqField pfs "typeName"))
            let pidx ← expectNat (← reqField pfs "idx")
            let (s, sSz) ← pLookupExprWithSize st (← expectNat (← reqField pfs "struct"))
            pure (RawProjExpr.proj tn pidx s, min (st.limit + 1) (sSz + 1))
          else if let some ltV := JVal.getField? fs "letE" then
            let ltfs ← expectObj ltV
            checkExactKeys ltfs 5
            let _ ← pLookupName st (← expectNat (← reqField ltfs "name"))
            let (ty, sTy) ← pLookupExprWithSize st (← expectNat (← reqField ltfs "type"))
            let (val, sVal) ← pLookupExprWithSize st (← expectNat (← reqField ltfs "value"))
            let (body, sBody) ← pLookupExprWithSize st (← expectNat (← reqField ltfs "body"))
            let _ ← expectBool (← reqField ltfs "nondep")
            pure (RawProjExpr.letE ty val body, min (st.limit + 1) (sTy + sVal + sBody + 1))
          else if let some nv := JVal.getField? fs "natVal" then
            let s ← expectStr nv
            match mode with
            | .unary bound =>
                match parseNatValDecimal bound s with
                | none => .error s!"invalid natVal literal '{s}'"
                | some (some n) => pure (RawProjExpr.natVal (some n), min (st.limit + 1) (2 * n + 1))
                | some none => pure (RawProjExpr.natVal none, 1)
            | .compactNat maxDigits | .compact maxDigits _ =>
                match parseNatValUnbounded maxDigits s with
                | none => .error s!"invalid natVal literal '{s}'"
                | some (some n) => pure (RawProjExpr.natVal (some n), 1)
                | some none => pure (RawProjExpr.natVal none, 1)
          else if let some sv := JVal.getField? fs "strVal" then
            let s ← expectStr sv
            if mode.allowsCompactStr then
              pure (RawProjExpr.strVal s, 1)
            else
              pure (RawProjExpr.unsupported "strVal", 1)
          else .error "expression record missing recognized constructor key"
        let exprs' ← st.exprs.insertFresh idx expr
        let sizes' ← st.exprSizes.insertFresh idx sz
        pure ({ st with exprs := exprs', exprSizes := sizes' }, (none : Option (ArenaProjDeclM mode)))) with
      | .ok r => .ok r
      | .error e => .rejected e
    else if let some thV := JVal.getField? fs "thm" then
      match (do
        checkExactKeys fs 1
        let tfs ← expectObj thV
        checkExactKeys tfs 5
        let name ← pLookupName st (← expectNat (← reqField tfs "name"))
        let levelParams ← pDecodeNameList st (← reqField tfs "levelParams")
        let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField tfs "type"))
        let (rawValue, valSz) ← pLookupExprWithSize st (← expectNat (← reqField tfs "value"))
        let _ ← pDecodeNameList st (← reqField tfs "all")
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in theorem '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if tySz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in theorem '{name}' type"
        else if valSz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in theorem '{name}' value"
        else
          match hTyRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawType,
                hValRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok awTy, .ok awVal =>
            if hty : specClosedN 0 awTy = true then
              if hval : specClosedN 0 awVal = true then
                if htyL : specLevelWF levelParams.length awTy = true then
                  if hvalL : specLevelWF levelParams.length awVal = true then
                    let rawTy := mode.lowerLits awTy
                    let rawVal := mode.lowerLits awVal
                    if specZetaSizeCapped st.limit [] rawTy > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in theorem '{name}' type"
                    else if specZetaSizeCapped st.limit [] rawVal > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in theorem '{name}' value"
                    else
                      have hAwTyCl : awTy.ClosedN 0 := (specClosedN_iff 0 awTy).mp hty
                      have hAwValCl : awVal.ClosedN 0 := (specClosedN_iff 0 awVal).mp hval
                      have hAwTyLw : awTy.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awTy).mp htyL
                      have hAwValLw : awVal.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awVal).mp hvalL
                      have hAwTyB : mode.rawBoundOk awTy = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hTyRes
                      have hAwValB : mode.rawBoundOk awVal = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hValRes
                      have hRawTyCl : rawTy.ClosedN 0 := mode.lowerLits_closedN hAwTyCl
                      have hRawValCl : rawVal.ClosedN 0 := mode.lowerLits_closedN hAwValCl
                      have hRawTyLw : rawTy.LevelWF levelParams.length := mode.lowerLits_levelWF hAwTyLw
                      have hRawValLw : rawVal.LevelWF levelParams.length := mode.lowerLits_levelWF hAwValLw
                      have hRawTyNL : mode.allowsLit rawTy = true := mode.lowerLits_allowsLit hAwTyB
                      have hRawValNL : mode.allowsLit rawVal = true := mode.lowerLits_allowsLit hAwValB
                      let ty := specZeta rawTy
                      let val := specZeta rawVal
                      let thm : ArenaProjTheoremM mode := {
                        name, levelParams, type := ty, value := val,
                        typeClosed := specZeta_closedN hRawTyCl,
                        valueClosed := specZeta_closedN hRawValCl,
                        typeLevelWF := specZeta_levelWF hRawTyLw,
                        valueLevelWF := specZeta_levelWF hRawValLw,
                        typeNoLetLit := specZeta_targetOk hRawTyNL,
                        valueNoLetLit := specZeta_targetOk hRawValNL,
                        rawType := ⟨rawTy, hRawTyCl, hRawTyLw, hRawTyNL, rfl,
                          awTy, hAwTyCl, hAwTyLw, hAwTyB, rfl⟩,
                        rawValue := ⟨rawVal, hRawValCl, hRawValLw, hRawValNL, rfl,
                          awVal, hAwValCl, hAwValLw, hAwValB, rfl⟩
                      }
                      .ok ({ st with seenDecls := name :: st.seenDecls }, some (.thm thm))
                  else .rejected s!"theorem '{name}' value has out-of-scope universe parameter"
                else .rejected s!"theorem '{name}' type has out-of-scope universe parameter"
              else .rejected s!"theorem '{name}' value has loose bound variable"
            else .rejected s!"theorem '{name}' type has loose bound variable"
    else if let some defV := JVal.getField? fs "def" then
      match (do
        checkExactKeys fs 1
        let dfs ← expectObj defV
        checkExactKeys dfs 7
        let name ← pLookupName st (← expectNat (← reqField dfs "name"))
        let levelParams ← pDecodeNameList st (← reqField dfs "levelParams")
        let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField dfs "type"))
        let (rawValue, valSz) ← pLookupExprWithSize st (← expectNat (← reqField dfs "value"))
        let hints ← parseDefHints (← reqField dfs "hints")
        let safety ← expectStr (← reqField dfs "safety")
        let allNames ← pDecodeNameList st (← reqField dfs "all")
        if safety != "safe" && safety != "unsafe" && safety != "partial" then
          .error s!"invalid definition safety '{safety}'"
        if allNames.isEmpty || !allNames.contains name then
          .error s!"definition '{name}' missing from its 'all' list"
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in definition '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz, hints, safety)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz, hints, safety) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if safety != "safe" then
          .declined s!"unsupported definition safety '{safety}' for '{name}'"
        else if tySz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in definition '{name}' type"
        else if valSz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in definition '{name}' value"
        else
          match hTyRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawType,
                hValRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok awTy, .ok awVal =>
            if hty : specClosedN 0 awTy = true then
              if hval : specClosedN 0 awVal = true then
                if htyL : specLevelWF levelParams.length awTy = true then
                  if hvalL : specLevelWF levelParams.length awVal = true then
                    let rawTy := mode.lowerLits awTy
                    let rawVal := mode.lowerLits awVal
                    if specZetaSizeCapped st.limit [] rawTy > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in definition '{name}' type"
                    else if specZetaSizeCapped st.limit [] rawVal > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in definition '{name}' value"
                    else
                      have hAwTyCl : awTy.ClosedN 0 := (specClosedN_iff 0 awTy).mp hty
                      have hAwValCl : awVal.ClosedN 0 := (specClosedN_iff 0 awVal).mp hval
                      have hAwTyLw : awTy.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awTy).mp htyL
                      have hAwValLw : awVal.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awVal).mp hvalL
                      have hAwTyB : mode.rawBoundOk awTy = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hTyRes
                      have hAwValB : mode.rawBoundOk awVal = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hValRes
                      have hRawTyCl : rawTy.ClosedN 0 := mode.lowerLits_closedN hAwTyCl
                      have hRawValCl : rawVal.ClosedN 0 := mode.lowerLits_closedN hAwValCl
                      have hRawTyLw : rawTy.LevelWF levelParams.length := mode.lowerLits_levelWF hAwTyLw
                      have hRawValLw : rawVal.LevelWF levelParams.length := mode.lowerLits_levelWF hAwValLw
                      have hRawTyNL : mode.allowsLit rawTy = true := mode.lowerLits_allowsLit hAwTyB
                      have hRawValNL : mode.allowsLit rawVal = true := mode.lowerLits_allowsLit hAwValB
                      let ty := specZeta rawTy
                      let val := specZeta rawVal
                      let df : ArenaProjDefM mode := {
                        name, levelParams, type := ty, value := val,
                        typeClosed := specZeta_closedN hRawTyCl,
                        valueClosed := specZeta_closedN hRawValCl,
                        typeLevelWF := specZeta_levelWF hRawTyLw,
                        valueLevelWF := specZeta_levelWF hRawValLw,
                        typeNoLetLit := specZeta_targetOk hRawTyNL,
                        valueNoLetLit := specZeta_targetOk hRawValNL,
                        rawType := ⟨rawTy, hRawTyCl, hRawTyLw, hRawTyNL, rfl,
                          awTy, hAwTyCl, hAwTyLw, hAwTyB, rfl⟩,
                        rawValue := ⟨rawVal, hRawValCl, hRawValLw, hRawValNL, rfl,
                          awVal, hAwValCl, hAwValLw, hAwValB, rfl⟩,
                        hints := hints
                      }
                      .ok ({ st with seenDecls := name :: st.seenDecls }, some (.defn df))
                  else .rejected s!"definition '{name}' value has out-of-scope universe parameter"
                else .rejected s!"definition '{name}' type has out-of-scope universe parameter"
              else .rejected s!"definition '{name}' value has loose bound variable"
            else .rejected s!"definition '{name}' type has loose bound variable"
    else if let some axV := JVal.getField? fs "axiom" then
      match (do
        checkExactKeys fs 1
        let afs ← expectObj axV
        checkExactKeys afs 4
        let name ← pLookupName st (← expectNat (← reqField afs "name"))
        let levelParams ← pDecodeNameList st (← reqField afs "levelParams")
        let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField afs "type"))
        let isUnsafe ← expectBool (← reqField afs "isUnsafe")
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in axiom '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, isUnsafe)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, isUnsafe) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if isUnsafe then .declined s!"unsupported unsafe axiom '{name}'"
        else if tySz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in axiom '{name}' type"
        else
          match hTyRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawType with
          | .declined r => .declined r
          | .rejected e => .rejected e
          | .ok awTy =>
            if hty : specClosedN 0 awTy = true then
              if htyL : specLevelWF levelParams.length awTy = true then
                let rawTy := mode.lowerLits awTy
                if specZetaSizeCapped st.limit [] rawTy > st.limit then
                  .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in axiom '{name}' type"
                else
                  have hAwTyCl : awTy.ClosedN 0 := (specClosedN_iff 0 awTy).mp hty
                  have hAwTyLw : awTy.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awTy).mp htyL
                  have hAwTyB : mode.rawBoundOk awTy = true :=
                    resolveProjExprAsWrittenWith_rawBoundOk hTyRes
                  have hRawTyCl : rawTy.ClosedN 0 := mode.lowerLits_closedN hAwTyCl
                  have hRawTyLw : rawTy.LevelWF levelParams.length := mode.lowerLits_levelWF hAwTyLw
                  have hRawTyNL : mode.allowsLit rawTy = true := mode.lowerLits_allowsLit hAwTyB
                  let ty := specZeta rawTy
                  let ax : ArenaProjAxiomM mode := {
                    name, levelParams, type := ty,
                    typeClosed := specZeta_closedN hRawTyCl,
                    typeLevelWF := specZeta_levelWF hRawTyLw,
                    typeNoLetLit := specZeta_targetOk hRawTyNL,
                    rawType := ⟨rawTy, hRawTyCl, hRawTyLw, hRawTyNL, rfl,
                      awTy, hAwTyCl, hAwTyLw, hAwTyB, rfl⟩
                  }
                  .ok ({ st with seenDecls := name :: st.seenDecls }, some (.axm ax))
              else .rejected s!"axiom '{name}' type has out-of-scope universe parameter"
            else .rejected s!"axiom '{name}' type has loose bound variable"
    else if let some opqV := JVal.getField? fs "opaque" then
      match (do
        checkExactKeys fs 1
        let ofs ← expectObj opqV
        checkExactKeys ofs 6
        let name ← pLookupName st (← expectNat (← reqField ofs "name"))
        let levelParams ← pDecodeNameList st (← reqField ofs "levelParams")
        let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField ofs "type"))
        let (rawValue, valSz) ← pLookupExprWithSize st (← expectNat (← reqField ofs "value"))
        let isUnsafe ← expectBool (← reqField ofs "isUnsafe")
        let allNames ← pDecodeNameList st (← reqField ofs "all")
        if allNames.isEmpty || !allNames.contains name then
          .error s!"opaque '{name}' missing from its 'all' list"
        if hasDuplicateNames levelParams then
          .error s!"duplicate universe parameter in opaque '{name}'"
        if st.seenDecls.contains name then
          .error s!"duplicate declaration name '{name}'"
        pure (name, levelParams, rawType, tySz, rawValue, valSz, isUnsafe)) with
      | .error e => .rejected e
      | .ok (name, levelParams, rawType, tySz, rawValue, valSz, isUnsafe) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else if isUnsafe then
          .declined s!"unsupported unsafe opaque '{name}'"
        else if tySz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in opaque '{name}' type"
        else if valSz > st.limit then
          .declined s!"expression tree size exceeds limit ({st.limit} nodes) in opaque '{name}' value"
        else
          match hTyRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawType,
                hValRes : resolveProjExprAsWrittenWith mode st.hasNatLits levelParams rawValue with
          | .declined r, _ => .declined r
          | _, .declined r => .declined r
          | .rejected e, _ => .rejected e
          | _, .rejected e => .rejected e
          | .ok awTy, .ok awVal =>
            if hty : specClosedN 0 awTy = true then
              if hval : specClosedN 0 awVal = true then
                if htyL : specLevelWF levelParams.length awTy = true then
                  if hvalL : specLevelWF levelParams.length awVal = true then
                    let rawTy := mode.lowerLits awTy
                    let rawVal := mode.lowerLits awVal
                    if specZetaSizeCapped st.limit [] rawTy > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in opaque '{name}' type"
                    else if specZetaSizeCapped st.limit [] rawVal > st.limit then
                      .declined s!"zeta-expanded expression exceeds limit ({st.limit} nodes) in opaque '{name}' value"
                    else
                      have hAwTyCl : awTy.ClosedN 0 := (specClosedN_iff 0 awTy).mp hty
                      have hAwValCl : awVal.ClosedN 0 := (specClosedN_iff 0 awVal).mp hval
                      have hAwTyLw : awTy.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awTy).mp htyL
                      have hAwValLw : awVal.LevelWF levelParams.length := (specLevelWF_iff levelParams.length awVal).mp hvalL
                      have hAwTyB : mode.rawBoundOk awTy = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hTyRes
                      have hAwValB : mode.rawBoundOk awVal = true :=
                        resolveProjExprAsWrittenWith_rawBoundOk hValRes
                      have hRawTyCl : rawTy.ClosedN 0 := mode.lowerLits_closedN hAwTyCl
                      have hRawValCl : rawVal.ClosedN 0 := mode.lowerLits_closedN hAwValCl
                      have hRawTyLw : rawTy.LevelWF levelParams.length := mode.lowerLits_levelWF hAwTyLw
                      have hRawValLw : rawVal.LevelWF levelParams.length := mode.lowerLits_levelWF hAwValLw
                      have hRawTyNL : mode.allowsLit rawTy = true := mode.lowerLits_allowsLit hAwTyB
                      have hRawValNL : mode.allowsLit rawVal = true := mode.lowerLits_allowsLit hAwValB
                      let ty := specZeta rawTy
                      let val := specZeta rawVal
                      let df : ArenaProjDefM mode := {
                        name, levelParams, type := ty, value := val,
                        typeClosed := specZeta_closedN hRawTyCl,
                        valueClosed := specZeta_closedN hRawValCl,
                        typeLevelWF := specZeta_levelWF hRawTyLw,
                        valueLevelWF := specZeta_levelWF hRawValLw,
                        typeNoLetLit := specZeta_targetOk hRawTyNL,
                        valueNoLetLit := specZeta_targetOk hRawValNL,
                        rawType := ⟨rawTy, hRawTyCl, hRawTyLw, hRawTyNL, rfl,
                          awTy, hAwTyCl, hAwTyLw, hAwTyB, rfl⟩,
                        rawValue := ⟨rawVal, hRawValCl, hRawValLw, hRawValNL, rfl,
                          awVal, hAwValCl, hAwValLw, hAwValB, rfl⟩,
                        isOpaque := true
                      }
                      .ok ({ st with seenDecls := name :: st.seenDecls }, some (.defn df))
                  else .rejected s!"opaque '{name}' value has out-of-scope universe parameter"
                else .rejected s!"opaque '{name}' type has out-of-scope universe parameter"
              else .rejected s!"opaque '{name}' value has loose bound variable"
            else .rejected s!"opaque '{name}' type has loose bound variable"
    else if let some qv := JVal.getField? fs "quot" then
      match (do
        checkExactKeys fs 1
        let qfs ← expectObj qv
        checkExactKeys qfs 4
        let kind ← expectStr (← reqField qfs "kind")
        let name ← pLookupName st (← expectNat (← reqField qfs "name"))
        let levelParams ← pDecodeNameList st (← reqField qfs "levelParams")
        let (rawType, tySz) ← pLookupExprWithSize st (← expectNat (← reqField qfs "type"))
        pure (kind, name, levelParams, rawType, tySz)) with
      | .error e => .rejected e
      | .ok (kind, name, levelParams, rawType, tySz) =>
        match stepQuotBuffer st.quotBuf st.seenDecls kind name levelParams (rawProjToCore rawType) tySz with
        | .rejected e => .rejected e
        | .declined r => .declined r
        | .ok (qb', none) => .ok ({ st with quotBuf := qb' }, none)
        | .ok (qb', some q) =>
          .ok ({ st with quotBuf := qb', seenDecls := quotFamilyNames ++ st.seenDecls }, some (.quot q))
    else if let some indV := JVal.getField? fs "inductive" then
      match (do
        checkExactKeys fs 1
        let ifs ← expectObj indV
        checkExactKeys ifs 3
        let rawTypes ← expectArr (← reqField ifs "types")
        let rawCtors ← expectArr (← reqField ifs "ctors")
        let rawRecs ← expectArr (← reqField ifs "recs")
        pure (rawTypes.toList, rawCtors.toList, rawRecs.toList)) with
      | .error e => .rejected e
      | .ok (rawTypes, rawCtors, rawRecs) =>
        if st.quotBuf.isPending then
          .declined "partial or interleaved quotient records"
        else
          match mapDecodeOutcome (pDecodeInductTypeClaim mode st) rawTypes with
          | .declined r => .declined r
          | .rejected e => .rejected e
          | .ok types =>
            match hne : types with
            | [] => .rejected "inductive record has empty 'types' array"
            | _ :: _ =>
              match mapDecodeOutcome (pDecodeCtorClaim mode st) rawCtors,
                    mapDecodeOutcome (pDecodeRecClaim mode st) rawRecs with
              | .declined r, _ => .declined r
              | _, .declined r => .declined r
              | .rejected e, _ => .rejected e
              | _, .rejected e => .rejected e
              | .ok ctors, .ok recs =>
                let blk : SpecInductBlock := {
                  types, ctors, recs,
                  typesNonEmpty := by rw [hne]; exact List.cons_ne_nil _ _
                }
                let allNames := blk.allExportedNames
                if hasDuplicateNames allNames then
                  .rejected s!"duplicate constant name inside inductive block '{blk.primaryName}'"
                else if allNames.any (st.seenDecls.contains ·) then
                  .rejected s!"duplicate declaration name in inductive block '{blk.primaryName}'"
                else
                  let hasNat' := st.hasNatLits || blk.isNatInductBlock
                  .ok ({ st with seenDecls := allNames ++ st.seenDecls, hasNatLits := hasNat' },
                       some (.induct blk))
    else
      .rejected "unrecognized NDJSON top-level record"

abbrev decodeProjRecord := decodeProjRecordWith (.unary natLitUnaryBound)

def decodeProjLineSliceWith (mode : LitMode) (st : ProjDecodeState) (bytes : ByteArray) (start stop : Nat) :
    DecodeOutcome (ProjDecodeState × Option (ArenaProjDeclM mode)) :=
  let nextLine := st.lineNo + 1
  let c0 := skipWs { bytes, pos := start, stop := stop }
  if c0.pos ≥ stop then .rejected s!"line {nextLine}: blank line"
  else
    match parseLineJSON bytes start stop with
    | .error e => .rejected s!"line {nextLine}: {e}"
    | .ok jv =>
      match decodeProjRecordWith mode { st with lineNo := nextLine } jv with
      | .ok r => .ok r
      | .declined r => .declined s!"line {nextLine}: {r}"
      | .rejected e => .rejected s!"line {nextLine}: {e}"

abbrev decodeProjLineSlice := decodeProjLineSliceWith (.unary natLitUnaryBound)

/-- Decode raw lean4export 3.1.0 NDJSON bytes into `Spec.Expr`-level declarations supporting `.proj`
under literal mode `mode` (`.unary`, `.compactNat`, or `.compact`). -/
def decodeProjBytesWith (mode : LitMode) (bytes : ByteArray) : DecodeOutcome (DecodedProjExportM mode) :=
  let n := bytes.size
  let rec go (lineStart pos : Nat) (st : ProjDecodeState) (acc : Array (ArenaProjDeclM mode)) :
      Nat → DecodeOutcome (DecodedProjExportM mode)
    | 0 => .declined "NDJSON scan fuel exhausted"
    | fuel + 1 =>
      if pos < n then
        if byteAt bytes pos == 0x0A then
          match decodeProjLineSliceWith mode st bytes lineStart pos with
          | .rejected e => .rejected e
          | .declined r => .declined r
          | .ok (st', some d) => go (pos + 1) (pos + 1) st' (acc.push d) fuel
          | .ok (st', none) => go (pos + 1) (pos + 1) st' acc fuel
        else
          go lineStart (pos + 1) st acc fuel
      else if lineStart < n then
        match decodeProjLineSliceWith mode st bytes lineStart n with
        | .rejected e => .rejected e
        | .declined r => .declined r
        | .ok (st', some d) =>
            if st'.quotBuf.isPending then
              .declined "incomplete quotient block (partial quot records at EOF)"
            else
              let ds := (acc.push d).toList
              .ok ⟨st'.metaInfo, ds, ds.any ArenaProjDeclM.hasProj⟩
        | .ok (st', none) =>
            if st'.quotBuf.isPending then
              .declined "incomplete quotient block (partial quot records at EOF)"
            else
              let ds := acc.toList
              .ok ⟨st'.metaInfo, ds, ds.any ArenaProjDeclM.hasProj⟩
      else if st.hasMeta then
        if st.quotBuf.isPending then
          .declined "incomplete quotient block (partial quot records at EOF)"
        else
          let ds := acc.toList
          .ok ⟨st.metaInfo, ds, ds.any ArenaProjDeclM.hasProj⟩
      else
        .rejected "export has no meta record"
  go 0 0 ({} : ProjDecodeState) #[] (n + 1)

abbrev decodeProjBytes (bytes : ByteArray) : DecodeOutcome DecodedProjExport :=
  decodeProjBytesWith (.unary natLitUnaryBound) bytes

end Mettapedia.Tools.Formats.Lean.ArenaProjNDJSON
