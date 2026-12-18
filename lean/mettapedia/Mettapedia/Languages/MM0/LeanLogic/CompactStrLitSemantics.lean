module

public import Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
public import Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
public import Mettapedia.Languages.Lean.Spec.Literals

/-!
# Modular Semantic Extension for Byte-Certified `conj.mm0` + `strlit.mm0`

Extends `CompactNatLitSemantics` to any MM0 `Theory` extending `StrLitSpecTables.leanStrLitTheory`
(`StrLitExtBase T`: sorts `0..13`, terms `0..92`, axioms `0..187`) WITHOUT copying any of the 109
`core + alpha + proj` or 63 `natlit` axiom tables, decoders, or soundness proofs, and allowing
higher additive layers (such as `natops.mm0`) to reuse all 16 `conj + strlit` proofs verbatim:

* `StrLitExtBase T` & `strLit_extBase : StrLitExtBase leanStrLitTheory`.
* `denCPList` & `denStrLitExpr`: exact Unicode scalar-value code-point list denotation
  (`Nat.isValidChar` enforced on every element), with a distinct non-literal sentinel
  `invalidStrLitSentinel` for invalid `cplist` terms so an ill-formed `strLit` term never
  denotes any `Spec.Expr.lit (.strVal _)`.
* `strLit_extExpr : ProjExtExpr leanStrLitTheory` handling both `natLit` (`64`) and `strLit` (`87`).
* `IsStrLitReady` & `mkStrLit_ready`: proves `∀ U Γ s, Spec.TypedDefEq ... (.lit (.strVal s))
  (Spec.strLitToConstructor s) String` directly from `Spec.TypedDefEq.strLitDF`, `natInduct`,
  `has E String`, and the 7 closed `U = 0, Γ = []` constant typing derivations — zero new world
  facts.
* `StrLitExtSemantics T`, `strLit_extClaims : ProjExtClaims leanStrLitTheory`, and
  `strLit_extSemantics : StrLitExtSemantics leanStrLitTheory`: delegates claims `65..83` verbatim
  to `semNatLitExtraClaim`, interprets `wconj` (`84`) as propositional `And`, and defines the
  5 string-literal claim heads `validCP` (`88`), `validCPs` (`89`), `charListOf` (`90`),
  `isStrNames` (`91`), and `isStrLit` (`92`).
* Polymorphic certified `ReadsTerm` decoders (`84..92`), `readsTerm_encodeCPList_den`,
  `readsTerm_strLit_encodeCPList_eval`, and `semClaimTerm_weakenBy_wconj`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics

open Lean4Lean Kernel
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren Sub
  rename renameArgs bindArgs weaken weakenVar liftRen liftSub argsToSub sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature instantiate instantiateArgs Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.LeanLogic
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjApartEncoding
open Mettapedia.Languages.MM0.LeanLogic.NatLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.StrLitSpecTables
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
  (SemName termSize argsSize termSize_cons1 termSize_cons2 argHead0 argTail argHead0_cons argTail_cons)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
open Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
open Mettapedia.Languages.MM0.LeanLogic.CompactNatLitSemantics
open Mettapedia.Languages.Lean
open Mettapedia.Languages.Lean.Spec.NatLitArith (natE zeroE succC)

/-! ## Section 1: `StrLitExtBase` and Code-Point List Denotation -/

/-- Any MM0 `Theory` extending `StrLitSpecTables.leanStrLitTheory` on sorts `0..13`, terms `0..92`,
and axioms `0..187`. Allows all `conj.mm0 + strlit.mm0` denotations, decoders, and soundness proofs
(`172..187`) to be reused verbatim by `natops.mm0` and future additive layers. -/
class StrLitExtBase (T : Theory) extends NatLitExtBase T where
  strLit_sort_ext : ∀ i < 14, T.sortSignature i = leanStrLitTheory.sortSignature i
  strLit_term_ext : ∀ i < 93, T.termSignature i = leanStrLitTheory.termSignature i
  strLit_thm_ext : ∀ i < 188, T.theoremSignature i = leanStrLitTheory.theoremSignature i

instance strLit_extBase : StrLitExtBase leanStrLitTheory where
  sort_ext := leanStrLitTheory_extends_leanProj.1
  term_ext := leanStrLitTheory_extends_leanProj.2.1
  thm_ext := leanStrLitTheory_extends_leanProj.2.2
  strict_only_expr := leanStrLit_sort_profile.1
  provable_only_claim := leanStrLit_sort_profile.2.1
  natLit_sort_ext := leanStrLitTheory_extends_leanNatLit.1
  natLit_term_ext := leanStrLitTheory_extends_leanNatLit.2.1
  natLit_thm_ext := leanStrLitTheory_extends_leanNatLit.2.2
  strLit_sort_ext _ _ := rfl
  strLit_term_ext _ _ := rfl
  strLit_thm_ext _ _ := rfl

theorem leanStrLitTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanStrLitTheory.theoremSignature id = some ax) : id < 188 := by
  have hmem : (id, ax) ∈ leanStrLitTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanStrLit_sort_profile.2.2.1 _ hmem

theorem leanStrLitTheory_thm_isSome (id : Fin 188) :
    (leanStrLitTheory.theoremSignature id.val).isSome = true :=
  List.all_eq_true.mp leanStrLit_sort_profile.2.2.2 id.val (List.mem_range.mpr id.isLt)

def mkStrLitSort {T : Theory} [B : StrLitExtBase T] (idx : Nat)
    (hlt : idx < 14) (hs : (leanStrLitTheory.sortSignature idx).isSome = true) : MM0Sort T :=
  ⟨idx, by rw [B.strLit_sort_ext idx hlt]; exact hs⟩

abbrev cplistSort {T : Theory} [StrLitExtBase T] : MM0Sort T :=
  mkStrLitSort cplistSortIdx (by decide) (by decide)

theorem termSig_strLit {T : Theory} [B : StrLitExtBase T] {tid : Nat} {td : TermDecl}
    (hlt : tid < 93 := by decide)
    (h : leanStrLitTheory.termSignature tid = some td := by
      (try dsimp [mkProjSort, mkNatLitSort, mkStrLitSort, posSort, bnumSort, cplistSort]); decide +kernel) :
    T.termSignature tid = some td :=
  (B.strLit_term_ext tid hlt).trans h

section StrLitTerms
variable {T : Theory} [StrLitExtBase T]

def mkFWConj {Γ : Ctx (FSig T)}
    (p q : FTerm Γ claimSort) : FTerm Γ claimSort :=
  .op (.inl (.inl ⟨wconjTermIdx, ⟨[.regular claimSortIdx ∅, .regular claimSortIdx ∅], claimSortIdx, ∅⟩,
    termSig_strLit, rfl, [([], claimSort), ([], claimSort)],
    termArity?_regulars [claimSort, claimSort] _ _⟩))
    (.cons (bs := []) p (.cons (bs := []) q .nil))

def mkFCPNil {Γ : Ctx (FSig T)} : FTerm Γ cplistSort :=
  .op (.inl (.inl ⟨cpNilTermIdx, ⟨[], cplistSortIdx, ∅⟩, termSig_strLit, rfl, [],
    termArity?_regulars [] _ _⟩)) .nil

def mkFCPCons {Γ : Ctx (FSig T)}
    (c : FTerm Γ bnumSort) (cs : FTerm Γ cplistSort) : FTerm Γ cplistSort :=
  .op (.inl (.inl ⟨cpConsTermIdx, ⟨[.regular bnumSortIdx ∅, .regular cplistSortIdx ∅], cplistSortIdx, ∅⟩,
    termSig_strLit, rfl, [([], bnumSort), ([], cplistSort)],
    termArity?_regulars [bnumSort, cplistSort] _ _⟩))
    (.cons (bs := []) c (.cons (bs := []) cs .nil))

def mkFStrLit {Γ : Ctx (FSig T)}
    (cs : FTerm Γ cplistSort) : FTerm Γ exprSort :=
  .op (.inl (.inl ⟨strLitTermIdx, ⟨[.regular cplistSortIdx ∅], exprSortIdx, ∅⟩, termSig_strLit, rfl,
    [([], cplistSort)], termArity?_regulars [cplistSort] _ _⟩)) (.cons (bs := []) cs .nil)

/-- Exact Unicode scalar-value list denotation of a `cplist`-sorted `FTerm`.
Returns `none` whenever any element fails `Nat.isValidChar` or the spine is malformed. -/
def denCPList {Γ : Ctx (FSig T)} : FTerm Γ cplistSort → Option (List Char)
  | .var _ => none
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 85 => some []
      | 86 =>
          if h : op.arity = [([], bnumSort), ([], cplistSort)] then
            match _hargs : h ▸ args' with
            | .cons c (.cons cs .nil) =>
                if hval : (denBnum c).isValidChar then
                  (denCPList cs).map (Char.ofNatAux (denBnum c) hval :: ·)
                else none
          else none
      | _ => none
  | .op (.inl (.inr _)) _ => none
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by exact (termSize_cons2 h args _hargs).2

theorem denCPList_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ cplistSort) :
    denCPList (OSLF.Binding.bind (S := FSig T) σ t) = denCPList t := by
  cases _ht : t with
  | var v =>
      exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [cplistSort, mkStrLitSort]; decide)) v)
  | op f args =>
      cases f with
      | inr p => exact PEmpty.elim p.key
      | inl f' =>
          cases f' with
          | inr _ => rw [OSLF.Binding.bind, denCPList.eq_def, denCPList.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denCPList.eq_def]
              conv_rhs => rw [denCPList.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], bnumSort), ([], cplistSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons c (.cons cs .nil) =>
                      have hc : denBnum (OSLF.Binding.bind (S := FSig T) σ c) = denBnum c :=
                        denBnum_bind hΓ σ c
                      have hcs : denCPList (OSLF.Binding.bind (S := FSig T) σ cs) = denCPList cs :=
                        denCPList_bind hΓ σ cs
                      have hcong : ∀ (a b : Nat) (o1 o2 : Option (List Char)), a = b → o1 = o2 →
                          (if hval : a.isValidChar then o1.map (Char.ofNatAux a hval :: ·) else none) =
                          (if hval : b.isValidChar then o2.map (Char.ofNatAux b hval :: ·) else none) := by
                        rintro _ _ _ _ rfl rfl; rfl
                      exact hcong _ _ _ _ hc hcs
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by rw [_ht]; simp only [termSize, argsSize]; omega

theorem denCPList_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (r : Ren (FSig T) Γ Δ) (t : FTerm Γ cplistSort) :
    denCPList (rename (S := FSig T) r t) = denCPList t := by
  rw [← bind_of_ren (S := FSig T)]
  exact denCPList_bind hΓ _ t

/-- Non-literal sentinel expression assigned to ill-formed / invalid-scalar `strLit` terms so that
an invalid `cplist` never denotes any `Spec.Expr.lit (.strVal _)`. -/
def invalidStrLitSentinel : Spec.Expr := .const `_mm0_invalid_strLit []

/-- Exact expression denotation of `(strLit cs)` in any `StrLitExtBase T`. -/
def denStrLitExpr {Γ : Ctx (FSig T)} (cs : FTerm Γ cplistSort) : Spec.Expr :=
  match denCPList cs with
  | some chars => .lit (.strVal (String.ofList chars))
  | none => invalidStrLitSentinel

theorem denStrLitExpr_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (cs : FTerm Γ cplistSort) :
    denStrLitExpr (OSLF.Binding.bind (S := FSig T) σ cs) = denStrLitExpr cs := by
  simp only [denStrLitExpr, denCPList_bind hΓ σ cs]

theorem denStrLitExpr_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (r : Ren (FSig T) Γ Δ) (cs : FTerm Γ cplistSort) :
    denStrLitExpr (rename (S := FSig T) r cs) = denStrLitExpr cs := by
  simp only [denStrLitExpr, denCPList_rename hΓ r cs]

theorem denStrLitExpr_liftN {Γ : Ctx (FSig T)} (cs : FTerm Γ cplistSort) (k : Nat) :
    (denStrLitExpr cs).liftN 1 k = denStrLitExpr cs := by
  unfold denStrLitExpr; cases denCPList cs <;> rfl

theorem denStrLitExpr_inst {Γ : Ctx (FSig T)} (cs : FTerm Γ cplistSort)
    (ea : Spec.Expr) (k : Nat) :
    (denStrLitExpr cs).inst ea k = denStrLitExpr cs := by
  unfold denStrLitExpr; cases denCPList cs <;> rfl

theorem denStrLitExpr_no_loose {Γ : Ctx (FSig T)} (cs : FTerm Γ cplistSort) (k : Nat) :
    (denStrLitExpr cs).hasLooseBVar k = false := by
  unfold denStrLitExpr; cases denCPList cs <;> rfl

end StrLitTerms

/-! ## Section 2: Reusable `ProjExtExpr` (`natLit` + `strLit`) & `StrLitExtSemantics` -/

/-- Reusable `ProjExtExpr` instance builder for any `StrLitExtBase T` whose extra expression
constructors are exactly `natLit` (`64`) and `strLit` (`87`). -/
@[instance_reducible] def mkStrLitProjExtExpr (T : Theory) [StrLitExtBase T] : ProjExtExpr T where
  evalExtra {Γ} op args e :=
    (op.id = natLitTermIdx ∧
      ∃ (h : op.arity = [([], bnumSort)]), e = .lit (.natVal (denBnum (argHead0 (h ▸ args))))) ∨
    (op.id = strLitTermIdx ∧
      ∃ (h : op.arity = [([], cplistSort)]), e = denStrLitExpr (argHead0 (h ▸ args)))
  extra_id_ge h := by
    rcases h with ⟨hid, _⟩ | ⟨hid, _⟩ <;> rw [hid] <;> decide
  extra_unique h1 h2 := by
    rcases h1 with ⟨hid1, _, rfl⟩ | ⟨hid1, _, rfl⟩ <;>
    rcases h2 with ⟨hid2, _, rfl⟩ | ⟨hid2, _, rfl⟩
    · rfl
    · rw [hid1] at hid2; cases hid2
    · rw [hid1] at hid2; cases hid2
    · rfl
  extra_rename {Γ Δ} hΓ r {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩ | ⟨hid, har, rfl⟩
    · left; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [renameArgs, liftRen, argHead0, denBnum_rename hΓ r a]
    · right; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [renameArgs, liftRen, argHead0, denStrLitExpr_rename hΓ r a]
  extra_of_rename {Γ Δ} hΓ r {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩ | ⟨hid, har, rfl⟩
    · left; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [renameArgs, liftRen, argHead0, denBnum_rename hΓ r a]
    · right; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [renameArgs, liftRen, argHead0, denStrLitExpr_rename hΓ r a]
  extra_bind {Γ Δ} hΓ σ {op args e} h := by
    rcases h with ⟨hid, har, rfl⟩ | ⟨hid, har, rfl⟩
    · left; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [bindArgs, liftSub, argHead0, denBnum_bind hΓ σ a]
    · right; refine ⟨hid, har, ?_⟩
      rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
      change Args (FSig T) oar Γ at args
      dsimp only at har; subst har
      match args with
      | .cons a .nil => simp only [bindArgs, liftSub, argHead0, denStrLitExpr_bind hΓ σ a]
  extra_liftN k h := by
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rfl
    · exact denStrLitExpr_liftN _ k
  extra_inst ea k h := by
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rfl
    · exact denStrLitExpr_inst _ ea k
  extra_no_loose k h := by
    rcases h with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · rfl
    · exact denStrLitExpr_no_loose _ k

instance strLit_extExpr : ProjExtExpr leanStrLitTheory :=
  mkStrLitProjExtExpr leanStrLitTheory

/-! ## Section 3: Polymorphic `charListExpr` and Self-Certifying `IsStrLitReady` (`mkStrLit_ready`) -/

/-- Polymorphic character-list constructor expression parameterized by the 4 head names. -/
def charListExpr (charN charOfNatN nilN consN : Lean.Name) : List Char → Spec.Expr
  | [] => .app (.const nilN [.zero]) (.const charN [])
  | c :: cs =>
      .app (.app (.app (.const consN [.zero]) (.const charN []))
        (.app (.const charOfNatN []) (.lit (.natVal c.toNat))))
        (charListExpr charN charOfNatN nilN consN cs)

theorem charListExpr_spec (cs : List Char) :
    charListExpr Spec.charName Spec.charOfNatName Spec.listNilName Spec.listConsName cs =
      Spec.charListToConstructor cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      simp only [charListExpr, Spec.charListToConstructor, List.foldr_cons]
      exact congrArg _ ih

theorem char_ofNatAux_toNat (n : Nat) (h : n.isValidChar) :
    (Char.ofNatAux n h).toNat = n := by
  simp [Char.ofNatAux, Char.toNat, UInt32.toNat_ofNatLT]

theorem char_ofNatAux_eq_self (c : Char) (h : c.toNat.isValidChar) :
    Char.ofNatAux c.toNat h = c :=
  Char.ext (UInt32.toNat_inj.mp (char_ofNatAux_toNat c.toNat h))

theorem charListToConstructor_instL (ls : List VLevel) :
    ∀ cs : List Char, (Spec.charListToConstructor cs).instL ls = Spec.charListToConstructor cs
  | [] => rfl
  | c :: cs => by
      simp only [Spec.charListToConstructor, List.foldr_cons, Spec.Expr.instL, List.map_cons,
        List.map_nil, VLevel.inst]
      exact congrArg _ (charListToConstructor_instL ls cs)

theorem strLitToConstructor_instL (ls : List VLevel) (s : String) :
    (Spec.strLitToConstructor s).instL ls = Spec.strLitToConstructor s := by
  simp only [Spec.strLitToConstructor, Spec.Expr.instL, List.map_nil, charListToConstructor_instL]

theorem strLitToConstructor_liftN (s : String) (n k : Nat) :
    (Spec.strLitToConstructor s).liftN n k = Spec.strLitToConstructor s :=
  (Spec.strLitToConstructor_closed s 0).liftN_eq (Nat.zero_le k)

/-- Semantic meaning of the per-file `isStrLit` local theorem certificate: every string literal
expands definitionally to `Spec.strLitToConstructor s` at type `String` in every `(U, Γ)`. -/
def IsStrLitReady (E : Spec.Env) (eqs : Spec.Equation → Prop) : Prop :=
  ∀ (U : Nat) (Γ : List Spec.LocalDecl) (s : String),
    Spec.TypedDefEq true .strictNeverZero E eqs U .safe Γ
      (.lit (.strVal s)) (Spec.strLitToConstructor s) (.const Spec.stringName [])

/-- **Soundness of `mkStrLit`**: derives `IsStrLitReady E eqs` directly from `SpecEnvWF`,
`Nat` inductive lookup, `String` constant lookup, and the 7 closed `U = 0, Γ = []` constant
typing derivations (zero new world facts). -/
theorem mkStrLit_ready {E : Spec.Env} {eqs : Spec.Equation → Prop}
    (hwf : SpecEnvWF E eqs)
    (hnat : E.lookup Spec.natName = some Spec.natInductInfo)
    (hstr : ∃ ci, E.lookup Spec.stringName = some ci ∧ Spec.constAllowed .safe ci)
    (hz : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] zeroE zeroE natE)
    (hs : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe [] succC succC (.forallE natE natE))
    (hChar : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.charName []) (.const Spec.charName []) (.sort (.succ .zero)))
    (hCharOfNat : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.charOfNatName []) (.const Spec.charOfNatName [])
      (.forallE natE (.const Spec.charName [])))
    (hNil : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.listNilName [.zero]) (.const Spec.listNilName [.zero])
      (.forallE (.sort (.succ .zero)) (.app (.const Spec.listName [.zero]) (.bvar 0))))
    (hCons : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.listConsName [.zero]) (.const Spec.listConsName [.zero])
      (.forallE (.sort (.succ .zero))
        (.forallE (.bvar 0)
          (.forallE (.app (.const Spec.listName [.zero]) (.bvar 1))
            (.app (.const Spec.listName [.zero]) (.bvar 2))))))
    (hOfList : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.const Spec.stringOfListName []) (.const Spec.stringOfListName [])
      (.forallE Spec.listCharTy (.const Spec.stringName []))) :
    IsStrLitReady E eqs := by
  have henv : Spec.EnvClosed E eqs := SpecEnvWF.toEnvClosed hwf
  have S : Spec.NatLitArith.Setting true .strictNeverZero E eqs 0 .safe := ⟨rfl, hnat, henv, hz, hs⟩
  have hCharList : ∀ cs : List Char,
      Spec.TypedHasType true .strictNeverZero E eqs 0 .safe []
        (Spec.charListToConstructor cs) Spec.listCharTy := by
    intro cs
    induction cs with
    | nil =>
        exact .appDF hNil hChar
    | cons c cs ih =>
        have hch : Spec.TypedHasType true .strictNeverZero E eqs 0 .safe []
            (.app (.const Spec.charOfNatName []) (.lit (.natVal c.toNat))) (.const Spec.charName []) :=
          .appDF hCharOfNat (S.litT [] c.toNat)
        exact .appDF (.appDF (.appDF hCons hChar) hch) ih
  intro U Γ s
  have hExp0 : Spec.TypedHasType true .strictNeverZero E eqs 0 .safe []
      (Spec.strLitToConstructor s) (.const Spec.stringName []) :=
    .appDF hOfList (hCharList s.toList)
  have hStr0 : Spec.TypedDefEq true .strictNeverZero E eqs 0 .safe []
      (.lit (.strVal s)) (Spec.strLitToConstructor s) (.const Spec.stringName []) :=
    .strLitDF rfl hstr hExp0
  exact lift_closed_nat_eq henv rfl (strLitToConstructor_instL [] s) rfl
    (fun _ _ => rfl) (strLitToConstructor_liftN s) (fun _ _ => rfl) hStr0 U Γ

/-! ## Section 4: `semStrLitExtraClaim`, `StrLitExtSemantics`, and `leanStrLitTheory` Instances -/

section StrLitClaimSem
variable {T : Theory} [StrLitExtBase T] [ProjExtExpr T]

def semStrLitExtraClaim (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (op : MM0Op T claimSort)
    (args : Args (FSig T) op.arity Γ) : Prop :=
  if op.id < 84 then
    semNatLitExtraClaim E eqs op args
  else
    match op.id with
    | 88 => -- validCP (c: bnum)
        if h : op.arity = [([], bnumSort)] then
          (denBnum (argHead0 (h ▸ args))).isValidChar
        else False
    | 89 => -- validCPs (cs: cplist)
        if h : op.arity = [([], cplistSort)] then
          ∃ chars : List Char, denCPList (argHead0 (h ▸ args)) = some chars
        else False
    | 90 => -- charListOf (charN charOfNatN nilN consN: name) (cs: cplist) (cl: expr)
        if h : op.arity = [([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort),
            ([], cplistSort), ([], exprSort)] then
          let xs := h ▸ args
          let charN := argHead0 xs
          let charOfNatN := argHead0 (argTail xs)
          let nilN := argHead0 (argTail (argTail xs))
          let consN := argHead0 (argTail (argTail (argTail xs)))
          let cs := argHead0 (argTail (argTail (argTail (argTail xs))))
          let cl := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          ∃ chars : List Char, denCPList cs = some chars ∧
            ∀ (cN coN nN csN : Lean.Name),
              denName charN = SemName.embed cN →
              denName charOfNatN = SemName.embed coN →
              denName nilN = SemName.embed nN →
              denName consN = SemName.embed csN →
              ∀ (ρ : GScope Γ), EvalExpr ρ cl (charListExpr cN coN nN csN chars)
        else False
    | 91 => -- isStrNames (strN ofListN charN charOfNatN listN nilN consN: name)
        if h : op.arity = [([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort),
            ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let strN := argHead0 xs
          let ofListN := argHead0 (argTail xs)
          let charN := argHead0 (argTail (argTail xs))
          let charOfNatN := argHead0 (argTail (argTail (argTail xs)))
          let listN := argHead0 (argTail (argTail (argTail (argTail xs))))
          let nilN := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          let consN := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail xs))))))
          denName strN = SemName.embed Spec.stringName ∧
          denName ofListN = SemName.embed Spec.stringOfListName ∧
          denName charN = SemName.embed Spec.charName ∧
          denName charOfNatN = SemName.embed Spec.charOfNatName ∧
          denName listN = SemName.embed Spec.listName ∧
          denName nilN = SemName.embed Spec.listNilName ∧
          denName consN = SemName.embed Spec.listConsName
        else False
    | 92 => -- isStrLit (E: world) (strN ofListN charN charOfNatN listN nilN consN: name)
        if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort),
            ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)] then
          let xs := h ▸ args
          let strN := argHead0 (argTail xs)
          let ofListN := argHead0 (argTail (argTail xs))
          let charN := argHead0 (argTail (argTail (argTail xs)))
          let charOfNatN := argHead0 (argTail (argTail (argTail (argTail xs))))
          let listN := argHead0 (argTail (argTail (argTail (argTail (argTail xs)))))
          let nilN := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail xs))))))
          let consN := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail xs)))))))
          denName strN = SemName.embed Spec.stringName ∧
          denName ofListN = SemName.embed Spec.stringOfListName ∧
          denName charN = SemName.embed Spec.charName ∧
          denName charOfNatN = SemName.embed Spec.charOfNatName ∧
          denName listN = SemName.embed Spec.listName ∧
          denName nilN = SemName.embed Spec.listNilName ∧
          denName consN = SemName.embed Spec.listConsName ∧
          IsStrLitReady E eqs
        else False
    | _ => False

theorem semStrLitExtraClaim_of_weaken (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {op : MM0Op T claimSort}
    {args : Args (FSig T) op.arity Γ}
    (hsem : semStrLitExtraClaim E eqs op
      (renameArgs (S := FSig T) (Δ := exprSort :: Γ) (fun _ v => .succ v) args)) :
    semStrLitExtraClaim E eqs op args := by
  unfold semStrLitExtraClaim at hsem ⊢
  by_cases hlt : op.id < 84
  · simp only [hlt, ↓reduceIte] at hsem ⊢
    exact semNatLitExtraClaim_of_weaken E eqs hΓ hsem
  · simp only [hlt, ↓reduceIte] at hsem ⊢
    rcases op with ⟨oid, otd, ohtd, ohsr, oar, ohar⟩
    change Args (FSig T) oar Γ at args
    dsimp only at hsem ⊢
    split at hsem
    · by_cases har : oar = [([], bnumSort)]
      · subst har
        match args with
        | .cons c .nil =>
            simpa only [renameArgs, liftRen, argHead0_cons, denBnum_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], cplistSort)]
      · subst har
        match args with
        | .cons cs .nil =>
            simpa only [renameArgs, liftRen, argHead0_cons, denCPList_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort),
          ([], cplistSort), ([], exprSort)]
      · subst har
        match args with
        | .cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons cs (.cons cl .nil))))) =>
            simp only [renameArgs, liftRen, argHead0_cons, argTail_cons,
              denName_rename hΓ, denCPList_rename hΓ, ↓reduceDIte] at hsem ⊢
            obtain ⟨chars, hcs, hev⟩ := hsem
            refine ⟨chars, hcs, fun cN coN nN csN h1 h2 h3 h4 ρ => ?_⟩
            exact (hev cN coN nN csN h1 h2 h3 h4 (dropZeroGScope ρ)).of_weaken_dropZero hΓ
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort),
          ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons n5 (.cons n6 (.cons n7 .nil)))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · by_cases har : oar = [([], worldSort), ([], nameSort), ([], nameSort), ([], nameSort),
          ([], nameSort), ([], nameSort), ([], nameSort), ([], nameSort)]
      · subst har
        match args with
        | .cons w (.cons n1 (.cons n2 (.cons n3 (.cons n4 (.cons n5 (.cons n6 (.cons n7 .nil))))))) =>
            simpa only [renameArgs, liftRen, argHead0_cons, argTail_cons, denName_rename hΓ, ↓reduceDIte] using hsem
      · simp only [har, ↓reduceDIte] at hsem
    · exact False.elim hsem

end StrLitClaimSem

/-- Semantic compatibility contract for any `StrLitExtBase T` extending `conj.mm0 + strlit.mm0`:
`strLit` (`87`) evaluates to `denStrLitExpr`, `wconj` (`84`) is the conjunction head, and claim
heads `88..92` agree with `semStrLitExtraClaim`. -/
class StrLitExtSemantics (T : Theory) [StrLitExtBase T] [ProjExtExpr T] [ProjExtClaims T]
    extends NatLitExtSemantics T where
  evalExtra_strLit : ∀ {Γ : Ctx (FSig T)} (op : MM0Op T exprSort)
    (args : Args (FSig T) op.arity Γ) (e : Spec.Expr),
    op.id = strLitTermIdx →
    (ProjExtExpr.evalExtra op args e ↔
      ∃ (h : op.arity = [([], cplistSort)]), e = denStrLitExpr (argHead0 (h ▸ args)))
  conjId_eq_wconj : (ProjExtClaims.conjId? T).map Subtype.val = some wconjTermIdx
  semExtraClaim_strLit : ∀ (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (op : MM0Op T claimSort) (args : Args (FSig T) op.arity Γ),
    88 ≤ op.id → op.id < 93 →
    (ProjExtClaims.semExtraClaim E eqs op args ↔ semStrLitExtraClaim E eqs op args)

instance strLit_extClaims : ProjExtClaims leanStrLitTheory where
  semExtraClaim := semStrLitExtraClaim
  extraClaim_of_weaken := semStrLitExtraClaim_of_weaken
  conjId? := some ⟨wconjTermIdx, by decide⟩

instance strLit_extSemantics : StrLitExtSemantics leanStrLitTheory where
  evalExtra_natLit op args e hid := by
    change ((op.id = natLitTermIdx ∧ _) ∨ (op.id = strLitTermIdx ∧ _)) ↔ _
    constructor
    · rintro (⟨_, h⟩ | ⟨hstr, _⟩)
      · exact h
      · rw [hid] at hstr; cases hstr
    · intro h; exact Or.inl ⟨hid, h⟩
  conjId_ge_natLit id h := by
    change some wconjTermIdx = some id at h
    cases h; decide
  semExtraClaim_natLit E eqs op args _ hhi := by
    change semStrLitExtraClaim E eqs op args ↔ semNatLitExtraClaim E eqs op args
    unfold semStrLitExtraClaim
    simp [hhi]
  evalExtra_strLit op args e hid := by
    change ((op.id = natLitTermIdx ∧ _) ∨ (op.id = strLitTermIdx ∧ _)) ↔ _
    constructor
    · rintro (⟨hnat, _⟩ | ⟨_, h⟩)
      · rw [hid] at hnat; cases hnat
      · exact h
    · intro h; exact Or.inr ⟨hid, h⟩
  conjId_eq_wconj := rfl
  semExtraClaim_strLit := fun _ _ {_} _ _ _ _ => Iff.rfl

section StrLitSemHelpers
variable {T : Theory} [StrLitExtBase T] [ProjExtExpr T] [ProjExtClaims T] [S_sl : StrLitExtSemantics T]

theorem evalExpr_strLit {Γ : Ctx (FSig T)} {ρ : GScope Γ}
    (tcs : FTerm Γ cplistSort) :
    EvalExpr ρ (mkFStrLit tcs) (denStrLitExpr tcs) :=
  EvalExpr.extra ((S_sl.evalExtra_strLit _ _ _ rfl).mpr ⟨rfl, rfl⟩)

theorem semClaimTerm_strLit_iff (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (op : MM0Op T claimSort)
    (args : Args (FSig T) op.arity Γ)
    (hlo : 88 ≤ op.id) (hhi : op.id < 93) :
    semClaimTerm E eqs (.op (.inl (.inl op)) args) ↔ semStrLitExtraClaim E eqs op args := by
  have hnotConj : ¬ ((ProjExtClaims.conjId? T).map Subtype.val = some op.id) := by
    rw [S_sl.conjId_eq_wconj]
    intro h; have h' := Option.some.inj h; simp [wconjTermIdx] at h'; omega
  have hmatch : semClaimTerm E eqs (.op (.inl (.inl op)) args) =
      ProjExtClaims.semExtraClaim E eqs op args := by
    unfold semClaimTerm semClaimWith
    rcases op with ⟨id, decl, hf, hr, ar, har⟩
    dsimp only at hlo hnotConj ⊢
    have hne : ∀ k < 59, id ≠ k := fun k hk => by omega
    split
    all_goals first
      | exact False.elim (hne _ (by decide) rfl)
      | exact ite_eq_right_of_eq_false _ _ (eq_false hnotConj)
  rw [hmatch]
  exact S_sl.semExtraClaim_strLit E eqs op args hlo hhi

theorem semClaimTerm_wconj_iff (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (p q : FTerm Γ claimSort) :
    semClaimTerm E eqs (mkFWConj p q) ↔ semClaimTerm E eqs p ∧ semClaimTerm E eqs q := by
  conv_lhs => unfold semClaimTerm semClaimWith mkFWConj
  have hc : (ProjExtClaims.conjId? T).map Subtype.val = some wconjTermIdx := S_sl.conjId_eq_wconj
  simp only [wconjTermIdx, hc, ↓reduceIte, ↓reduceDIte, semClaimConj_eq_semClaimTerm]
  exact Iff.rfl

end StrLitSemHelpers

/-! ## Section 5: Polymorphic Certified `ReadsTerm` Decoders for Terms `84..92` -/

section StrLitDecoders

variable {T : Theory} [StrLitExtBase T]
variable {B : Frame (mm0Sig T)} {rm : RegMap T B}
variable {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
variable (σ : OSLF.Binding.ContextualFamily.Assignment
  (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)

theorem reads_cpNil {t} (hr : ReadsTerm rm env_v (.term 85) cplistSort t) :
    denCPList (instF σ t) = some [] := by
  have h := reads_op0 (T := T) (tid := 85) (sr := cplistSort) termSig_strLit (hr := hr)
  subst h
  exact (denCPList.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs])

theorem reads_cpCons {c cs t}
    (hr : ReadsTerm rm env_v (.app (.app (.term 86) c) cs) cplistSort t) :
    ∃ tc tcs, ReadsTerm rm env_v c bnumSort tc ∧ ReadsTerm rm env_v cs cplistSort tcs ∧
      denCPList (instF σ t) =
        if hval : (denBnum (instF σ tc)).isValidChar then
          (denCPList (instF σ tcs)).map (Char.ofNatAux (denBnum (instF σ tc)) hval :: ·)
        else none := by
  obtain ⟨tc, tcs, hc, hcs, rfl⟩ := reads_op2 (T := T) (tid := 86)
    (s₁ := bnumSort) (s₂ := cplistSort) (sr := cplistSort) termSig_strLit (hr := hr)
  exact ⟨tc, tcs, hc, hcs, (denCPList.eq_def _).trans (by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_strLit {cs t}
    (hr : ReadsTerm rm env_v (.app (.term 87) cs) exprSort t) :
    ∃ tcs, ReadsTerm rm env_v cs cplistSort tcs ∧
      instF σ t = mkFStrLit (instF σ tcs) := by
  obtain ⟨tcs, hcs, rfl⟩ := reads_op1 (T := T) (tid := 87)
    (s₁ := cplistSort) (sr := exprSort) termSig_strLit (hr := hr)
  exact ⟨tcs, hcs, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFStrLit]; rfl⟩

variable [ProjExtExpr T] [ProjExtClaims T] [StrLitExtSemantics T]
variable (E : Spec.Env) (eqs : Spec.Equation → Prop)

theorem reads_wconj {p q t}
    (hr : ReadsTerm rm env_v (.app (.app (.term 84) p) q) claimSort t) :
    ∃ tp tq, ReadsTerm rm env_v p claimSort tp ∧ ReadsTerm rm env_v q claimSort tq ∧
      (semClaimTerm E eqs (instF σ t) ↔
        semClaimTerm E eqs (instF σ tp) ∧ semClaimTerm E eqs (instF σ tq)) := by
  obtain ⟨tp, tq, hp, hq, rfl⟩ := reads_op2 (T := T) (tid := 84)
    (s₁ := claimSort) (s₂ := claimSort) (sr := claimSort) termSig_strLit (hr := hr)
  refine ⟨tp, tq, hp, hq, ?_⟩
  change semClaimTerm E eqs (mkFWConj (instF σ tp) (instF σ tq)) ↔ _
  exact semClaimTerm_wconj_iff E eqs (instF σ tp) (instF σ tq)

theorem reads_validCP {c t}
    (hr : ReadsTerm rm env_v (.app (.term 88) c) claimSort t) :
    ∃ tc, ReadsTerm rm env_v c bnumSort tc ∧
      (semClaimTerm E eqs (instF σ t) ↔ (denBnum (instF σ tc)).isValidChar) := by
  obtain ⟨tc, hc, rfl⟩ := reads_op1 (T := T) (tid := 88)
    (s₁ := bnumSort) (sr := claimSort) termSig_strLit (hr := hr)
  exact ⟨tc, hc, (semClaimTerm_strLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semStrLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_validCPs {cs t}
    (hr : ReadsTerm rm env_v (.app (.term 89) cs) claimSort t) :
    ∃ tcs, ReadsTerm rm env_v cs cplistSort tcs ∧
      (semClaimTerm E eqs (instF σ t) ↔ ∃ chars : List Char, denCPList (instF σ tcs) = some chars) := by
  obtain ⟨tcs, hcs, rfl⟩ := reads_op1 (T := T) (tid := 89)
    (s₁ := cplistSort) (sr := claimSort) termSig_strLit (hr := hr)
  exact ⟨tcs, hcs, (semClaimTerm_strLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
    simp only [instF, liftRuleArgs, instantiateArgs, semStrLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_charListOf {charN charOfNatN nilN consN cs cl t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 90)
      charN) charOfNatN) nilN) consN) cs) cl) claimSort t) :
    ∃ tcN tcoN tnN tcsN tcs tcl,
      ReadsTerm rm env_v charN nameSort tcN ∧ ReadsTerm rm env_v charOfNatN nameSort tcoN ∧
      ReadsTerm rm env_v nilN nameSort tnN ∧ ReadsTerm rm env_v consN nameSort tcsN ∧
      ReadsTerm rm env_v cs cplistSort tcs ∧ ReadsTerm rm env_v cl exprSort tcl ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ chars : List Char, denCPList (instF σ tcs) = some chars ∧
          ∀ (cN coN nN csN : Lean.Name),
            denName (instF σ tcN) = SemName.embed cN →
            denName (instF σ tcoN) = SemName.embed coN →
            denName (instF σ tnN) = SemName.embed nN →
            denName (instF σ tcsN) = SemName.embed csN →
            ∀ (ρ : GScope Γ), EvalExpr ρ (instF σ tcl) (charListExpr cN coN nN csN chars)) := by
  obtain ⟨tcN, tcoN, tnN, tcsN, tcs, tcl, h1, h2, h3, h4, h5, h6, rfl⟩ :=
    reads_op6 (T := T) (tid := 90)
      (s₁ := nameSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort)
      (s₅ := cplistSort) (s₆ := exprSort) (sr := claimSort) termSig_strLit (hr := hr)
  exact ⟨tcN, tcoN, tnN, tcsN, tcs, tcl, h1, h2, h3, h4, h5, h6,
    (semClaimTerm_strLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semStrLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isStrNames {strN ofListN charN charOfNatN listN nilN consN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.term 91)
      strN) ofListN) charN) charOfNatN) listN) nilN) consN) claimSort t) :
    ∃ tsN tolN tcN tcoN tlN tnN tcsN,
      ReadsTerm rm env_v strN nameSort tsN ∧ ReadsTerm rm env_v ofListN nameSort tolN ∧
      ReadsTerm rm env_v charN nameSort tcN ∧ ReadsTerm rm env_v charOfNatN nameSort tcoN ∧
      ReadsTerm rm env_v listN nameSort tlN ∧ ReadsTerm rm env_v nilN nameSort tnN ∧
      ReadsTerm rm env_v consN nameSort tcsN ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tsN) = SemName.embed Spec.stringName ∧
        denName (instF σ tolN) = SemName.embed Spec.stringOfListName ∧
        denName (instF σ tcN) = SemName.embed Spec.charName ∧
        denName (instF σ tcoN) = SemName.embed Spec.charOfNatName ∧
        denName (instF σ tlN) = SemName.embed Spec.listName ∧
        denName (instF σ tnN) = SemName.embed Spec.listNilName ∧
        denName (instF σ tcsN) = SemName.embed Spec.listConsName) := by
  obtain ⟨tsN, tolN, tcN, tcoN, tlN, tnN, tcsN, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
    reads_op7 (T := T) (tid := 91)
      (s₁ := nameSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort)
      (s₅ := nameSort) (s₆ := nameSort) (s₇ := nameSort) (sr := claimSort) termSig_strLit (hr := hr)
  exact ⟨tsN, tolN, tcN, tcoN, tlN, tnN, tcsN, h1, h2, h3, h4, h5, h6, h7,
    (semClaimTerm_strLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semStrLitExtraClaim, ↓reduceDIte]; rfl)⟩

theorem reads_isStrLit {w strN ofListN charN charOfNatN listN nilN consN t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.app (.term 92)
      w) strN) ofListN) charN) charOfNatN) listN) nilN) consN) claimSort t) :
    ∃ tw tsN tolN tcN tcoN tlN tnN tcsN,
      ReadsTerm rm env_v w worldSort tw ∧
      ReadsTerm rm env_v strN nameSort tsN ∧ ReadsTerm rm env_v ofListN nameSort tolN ∧
      ReadsTerm rm env_v charN nameSort tcN ∧ ReadsTerm rm env_v charOfNatN nameSort tcoN ∧
      ReadsTerm rm env_v listN nameSort tlN ∧ ReadsTerm rm env_v nilN nameSort tnN ∧
      ReadsTerm rm env_v consN nameSort tcsN ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denName (instF σ tsN) = SemName.embed Spec.stringName ∧
        denName (instF σ tolN) = SemName.embed Spec.stringOfListName ∧
        denName (instF σ tcN) = SemName.embed Spec.charName ∧
        denName (instF σ tcoN) = SemName.embed Spec.charOfNatName ∧
        denName (instF σ tlN) = SemName.embed Spec.listName ∧
        denName (instF σ tnN) = SemName.embed Spec.listNilName ∧
        denName (instF σ tcsN) = SemName.embed Spec.listConsName ∧
        IsStrLitReady E eqs) := by
  obtain ⟨tw, tsN, tolN, tcN, tcoN, tlN, tnN, tcsN, hw, h1, h2, h3, h4, h5, h6, h7, rfl⟩ :=
    reads_op8 (T := T) (tid := 92)
      (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := nameSort)
      (s₅ := nameSort) (s₆ := nameSort) (s₇ := nameSort) (s₈ := nameSort)
      (sr := claimSort) termSig_strLit (hr := hr)
  exact ⟨tw, tsN, tolN, tcN, tcoN, tlN, tnN, tcsN, hw, h1, h2, h3, h4, h5, h6, h7,
    (semClaimTerm_strLit_iff E eqs _ _ (by dsimp; decide) (by dsimp; decide)).trans (by
      simp only [instF, liftRuleArgs, instantiateArgs, semStrLitExtraClaim, ↓reduceDIte]; rfl)⟩

end StrLitDecoders

/-! ## Section 6: Apart-Encoding Evaluation for `encodeCPList`, `strLit`, and `wconj` -/

section StrLitApartEval
variable {T : Theory} [StrLitExtBase T]

theorem readsTerm_encodeCPList_den
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ} :
    ∀ {cs : List Char}
      {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ cplistSort},
      ReadsTerm rm env_v (encodeCPList cs) cplistSort t →
      denCPList (instF σ' t) = some cs
  | [], _, hr => reads_cpNil σ' hr
  | c :: cs, _, hr => by
      simp only [encodeCPList, projOp, cpConsTermIdx, List.foldl] at hr
      obtain ⟨tc, tcs, hc, hcs, hden⟩ := reads_cpCons σ' hr
      have hcEq : denBnum (instF σ' tc) = c.toNat := readsTerm_encodeBnum_den σ' hc
      have hcsEq : denCPList (instF σ' tcs) = some cs := readsTerm_encodeCPList_den σ' hcs
      have hval : (denBnum (instF σ' tc)).isValidChar := hcEq ▸ c.valid
      rw [hden]
      simp only [hval, ↓reduceDIte, hcsEq, Option.map_some]
      congr 1; congr 1
      exact Char.ext (UInt32.toNat_inj.mp ((char_ofNatAux_toNat _ hval).trans hcEq))

variable [ProjExtExpr T] [ProjExtClaims T] [StrLitExtSemantics T]

/-- Exact evaluation witness for `ProjRouteSound.evalStrLit` on any `StrLitExtSemantics T`. -/
theorem readsTerm_strLit_encodeCPList_eval
    {F : Frame (mm0Sig T)} {rm : RegMap T F}
    (σ' : OSLF.Binding.ContextualFamily.Assignment
      (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Δ}
    {ρ : GScope Δ} {s : String}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ exprSort}
    (hr : ReadsTerm rm env_v (projOp strLitTermIdx [encodeCPList s.toList]) exprSort t) :
    EvalExpr ρ (instF σ' t) (.lit (.strVal s)) := by
  simp only [projOp, strLitTermIdx, List.foldl] at hr
  obtain ⟨tcs, hcs, hd⟩ := reads_strLit σ' hr
  have hden : denCPList (instF σ' tcs) = some s.toList := readsTerm_encodeCPList_den σ' hcs
  have hev := evalExpr_strLit (T := T) (ρ := ρ) (instF σ' tcs)
  rw [hd]
  simpa only [denStrLitExpr, hden, String.ofList_toList] using hev

/-- Exact conjunction hypothesis witness for `ProjRouteSound.wconjHyp` on any `StrLitExtSemantics T`. -/
theorem semClaimTerm_weakenBy_wconj (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ_w : Ctx (FSig T)} (Δ : Ctx (FSig T))
    {rm_w : RegMap T B_world} {env_w : VarEnv (mm0Sig T) Γ_w}
    {l r : Preterm} {t : GTerm Γ_w claimSort}
    (hread : ReadsTerm rm_w env_w (projOp wconjTermIdx [l, r]) claimSort t) :
    ∃ tl tr,
      ReadsTerm rm_w env_w l claimSort tl ∧
      ReadsTerm rm_w env_w r claimSort tr ∧
      (semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tl)) →
       semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm tr)) →
       semClaimTerm E eqs (rename (S := FSig T) (weakenBy (S := FSig T) Δ) (freezeTerm t))) := by
  simp only [projOp, wconjTermIdx, List.foldl] at hread
  obtain ⟨tl, tr, hl, hr, rfl⟩ := reads_op2 (T := T) (tid := 84)
    (s₁ := claimSort) (s₂ := claimSort) (sr := claimSort) termSig_strLit (hr := hread)
  refine ⟨tl, tr, hl, hr, fun hL hR => ?_⟩
  simp only [freezeTerm, freezeArgs, rename, OSLF.Binding.renameArgs, OSLF.Binding.liftRen]
  exact (semClaimTerm_wconj_iff E eqs _ _).mpr ⟨hL, hR⟩

end StrLitApartEval

end Mettapedia.Languages.MM0.LeanLogic.CompactStrLitSemantics
