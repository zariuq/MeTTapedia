module

import all Lean.Level
public import Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
public import Mettapedia.Languages.MM0.LeanLogic.UniverseSoundness

/-!
# Soundness of Inherited `core.mm0 + alpha.mm0` Axioms (`0..81`) in `proj.mm0`

Proves all 82 inherited table-generated `AxiomSoundAt E eqs id` obligations (`0..81`) directly
against `ProjProjSpecTables.leanProjTheory.theoremSignature id` into
`Spec.TypedDefEq true .strictNeverZero E eqs U .safe`, together with the certified decoders and
dependency-link helpers shared by `LeanProjAxiomSoundness` for axioms `82..108`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness

open Lean4Lean Kernel
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren Sub
  rename renameArgs bindArgs weaken weakenVar liftRen liftSub argsToSub sameVar sameVar_self
  rename_bind bind_rename rename_comp rename_id)
open Mettapedia.OSLF.Binding.ContextualFamily (signature instantiate instantiateArgs
  instantiate_rename instantiate_generator generator Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.Lean
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
  (SemName FreeIn FreeInArgs freeIn_rename_iff not_freeIn_rename_of_avoid rename_congr_freeIn
   rename_inj_freeIn weaken_inj freeIn_bind_imp argHead0 argHead argTail leanSemTheory
   leanSemTheory_holds_iff lookupVarArgs_to_ren ctxVars_var_pos allowedVarsIdx_getElem)
open Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics

/-! ## Section 1: Generic `ReadsTerm` Uniqueness, Constructor Unpacking, and `unpackAx` -/

abbrev instF {T : Theory} [ProjExtBase T] {B : Frame (mm0Sig T)}
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)
    {Δ : Ctx (mm0Sig T)} {s : MM0Sort T}
    (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Δ s) :
    FTerm Δ s :=
  instantiate σ (liftRuleTerm t)

mutual
/-- `ReadsTerm` is functional in the read GSLT term (and sort). -/
theorem readsTerm_unique {T : Theory} {B : Frame (mm0Sig T)} {rm : RegMap T B} :
    ∀ {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm}
      {s₁ s₂ : MM0Sort T}
      {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s₁}
      {t₂ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s₂},
      ReadsTerm rm env e s₁ t₁ → ReadsTerm rm env e s₂ t₂ →
      s₁ = s₂ ∧ HEq t₁ t₂
  | _, _, _, _, _, _, _, .bvar h1, h2 => by
      generalize he : Preterm.var _ = e' at h2
      cases h2 with
      | bvar h2' =>
          cases Preterm.var.inj he
          have h := Option.some.inj (h1.symm.trans h2')
          rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hv⟩
          cases eq_of_heq hv
          exact ⟨rfl, HEq.rfl⟩
      | rvar h2' _ _ => cases Preterm.var.inj he; rw [h1] at h2'; cases h2'
      | term _ _ _ _ =>
          have hsp := congrArg spine he
          rw [spine_var, spine_applyArgs_term] at hsp; cases hsp
  | _, _, _, _, _, _, _, .rvar h1 hr1 hl1, h2 => by
      generalize he : Preterm.var _ = e' at h2
      cases h2 with
      | bvar h2' => cases Preterm.var.inj he; rw [h1] at h2'; cases h2'
      | rvar _ hr2 hl2 =>
          cases Preterm.var.inj he
          have h := Option.some.inj (hr1.symm.trans hr2)
          rcases Sigma.mk.inj_iff.mp h with ⟨rfl, hdeps⟩
          cases eq_of_heq hdeps
          have hv := Option.some.inj (hl1.symm.trans hl2)
          subst hv
          exact ⟨rfl, HEq.rfl⟩
      | term _ _ _ _ =>
          have hsp := congrArg spine he
          rw [spine_var, spine_applyArgs_term] at hsp; cases hsp
  | _, _, _, s₁, s₂, _, _, .term op₁ hb1 hr1 ha1, h2 => by
      generalize he : Preterm.applyArgs (.term op₁.id) _ = e' at h2
      cases h2 with
      | bvar _ =>
          have hsp := congrArg spine he
          rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
      | rvar _ _ _ =>
          have hsp := congrArg spine he
          rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
      | term op₂ hb2 hr2 ha2 =>
          have hsp := congrArg spine he
          rw [spine_applyArgs_term, spine_applyArgs_term] at hsp
          rcases Prod.mk.inj hsp with ⟨hid, rfl⟩
          have hidEq : op₁.id = op₂.id := Preterm.term.inj hid
          have hdecl : op₁.decl = op₂.decl := Option.some.inj (op₁.found.symm.trans (hidEq ▸ op₂.found))
          have hsEq : s₁ = s₂ := Subtype.ext (op₁.retSort.symm.trans (congrArg TermDecl.resultSort hdecl |>.trans op₂.retSort))
          subst hsEq
          have hopEq : op₁ = op₂ := MM0Op.ext hidEq
          subst hopEq
          obtain rfl := Option.some.inj (hb1.symm.trans hb2)
          obtain rfl := Option.some.inj (hr1.symm.trans hr2)
          obtain rfl := readsArgs_unique ha1 ha2
          exact ⟨rfl, HEq.rfl⟩

theorem readsArgs_unique {T : Theory} {B : Frame (mm0Sig T)} {rm : RegMap T B} :
    ∀ {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {td : TermDecl}
      {bargs : List (Nat × Nat × MM0Sort T)}
      {as : List (List (MM0Sort T) × MM0Sort T)} {rargs : List (Finset Nat × Preterm)}
      {g₁ g₂ : Args (signature (mm0Sig T) B.arity) as Γ},
      ReadsArgs rm env td bargs as rargs g₁ → ReadsArgs rm env td bargs as rargs g₂ →
      g₁ = g₂
  | _, _, _, _, _, _, _, _, .nil, .nil => rfl
  | _, _, _, _, _, _, _, _,
      .cons hbl1 hhd1 htl1, .cons hbl2 hhd2 htl2 => by
      have hxs := Option.some.inj (hbl1.symm.trans hbl2)
      subst hxs
      have h1 := eq_of_heq (readsTerm_unique hhd1 hhd2).2
      subst h1
      rw [readsArgs_unique htl1 htl2]
end

theorem readsTerm_eq {T : Theory} {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ} {e : Preterm} {s : MM0Sort T}
    {t₁ t₂ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s}
    (h1 : ReadsTerm rm env e s t₁) (h2 : ReadsTerm rm env e s t₂) : t₁ = t₂ :=
  eq_of_heq (readsTerm_unique h1 h2).2

abbrev axOf (id : Nat) : TheoremDecl :=
  match leanProjDecls.find? (fun d => match d.admission with | .axiomDecl i _ => i == id | _ => false) with
  | some ⟨.axiomDecl _ ax, _⟩ => ax
  | _ => ⟨[], [], .term 0⟩

theorem leanProjTheory_thm_eq_axOf (id : Fin 109) :
    leanProjTheory.theoremSignature id.val = some (axOf id.val) := by
  fin_cases id <;> decide +kernel

section ExtCoreAxioms
variable {T : Theory} [B_ext : ProjExtBase T]

/-! ### Generic `ReadsTerm` inversion by arity (`0..6`, plus binding `lam`/`pi`/`subst`) -/

omit B_ext in
private theorem reads_term_head {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {td : TermDecl} {ar : List (List (MM0Sort T) × MM0Sort T)}
    {sr : MM0Sort T}
    (htd : T.termSignature tid = some td)
    (hsr : td.resultSort = sr.val)
    (har : termArity? T td = some ar)
    {args : List Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (Preterm.applyArgs (.term tid) args) sr t) :
    ∃ (bargs : List (Nat × Nat × MM0Sort T))
      (rargs : List (Finset Nat × Preterm))
      (gargs : Args (signature (mm0Sig T) B.arity) ar Γ),
      collectBoundArgs T 0 td.arguments args = some bargs ∧
      collectRegularArgs td td.arguments args = some rargs ∧
      ReadsArgs rm env td bargs ar rargs gargs ∧
      t = .op (.inl ⟨tid, td, htd, hsr, ar, har⟩) gargs := by
  generalize he : Preterm.applyArgs (.term tid) args = e at hr
  cases hr with
  | bvar _ =>
      have hsp := congrArg spine he; rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
  | rvar _ _ _ =>
      have hsp := congrArg spine he; rw [spine_applyArgs_term, spine_var] at hsp; cases hsp
  | @term _ _ _ op args' bargs rargs gargs hcb hcr hra =>
      have hsp := congrArg spine he
      rw [spine_applyArgs_term, spine_applyArgs_term] at hsp
      rcases Prod.mk.inj hsp with ⟨hid, rfl⟩
      have hidEq : tid = op.id := Preterm.term.inj hid
      have hopEq : (⟨tid, td, htd, hsr, ar, har⟩ : MM0Op T sr) = op :=
        MM0Op.ext hidEq
      subst hopEq
      exact ⟨bargs, rargs, gargs, hcb, hcr, hra, rfl⟩

omit B_ext in
private theorem readsArgs_inv_nil {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {td : TermDecl} {bargs : List (Nat × Nat × MM0Sort T)}
    {gargs : Args (signature (mm0Sig T) B.arity) [] Γ}
    (_ : ReadsArgs rm env td bargs [] [] gargs) :
    gargs = .nil := by
  cases gargs; rfl

omit B_ext in
private theorem readsArgs_inv_cons0 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {td : TermDecl} {bargs : List (Nat × Nat × MM0Sort T)}
    {s : MM0Sort T} {as : List (List (MM0Sort T) × MM0Sort T)}
    {arg : Preterm} {rs : List (Finset Nat × Preterm)}
    {gargs : Args (signature (mm0Sig T) B.arity) (([], s) :: as) Γ}
    (h : ReadsArgs rm env td bargs (([], s) :: as) ((∅, arg) :: rs) gargs) :
    ∃ (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ s)
      (rest : Args (signature (mm0Sig T) B.arity) as Γ),
      ReadsTerm rm env arg s t ∧ ReadsArgs rm env td bargs as rs rest ∧
      gargs = .cons (bs := []) t rest := by
  cases h with
  | cons hbl hhd htl =>
      have hbd : boundDeps td.arguments ∅ = [] := by
        unfold boundDeps; simp
      rw [hbd] at hbl
      cases hbl
      exact ⟨_, _, hhd, htl, rfl⟩

private theorem readsArgs_inv_cons1 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {td : TermDecl} {u : Nat}
    {as : List (List (MM0Sort T) × MM0Sort T)}
    {arg : Preterm} {rs : List (Finset Nat × Preterm)}
    {gargs : Args (signature (mm0Sig T) B.arity) (([exprSort], exprSort) :: as) Γ}
    (hbd : boundDeps td.arguments {0} = [0])
    (h : ReadsArgs rm env td [(0, u, exprSort)] (([exprSort], exprSort) :: as) (({0}, arg) :: rs) gargs) :
    ∃ (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) (exprSort :: Γ) exprSort)
      (rest : Args (signature (mm0Sig T) B.arity) as Γ),
      ReadsTerm rm (VarEnv.cons u exprSort env) arg exprSort t ∧
      ReadsArgs rm env td [(0, u, exprSort)] as rs rest ∧
      gargs = .cons (bs := [exprSort]) t rest := by
  cases h with
  | cons hbl hhd htl =>
      rw [hbd] at hbl
      simp only [buildBinderList, List.lookup, BEq.rfl, ↓reduceIte, Bind.bind, Option.bind,
        Option.some.injEq] at hbl
      subst hbl
      exact ⟨_, _, hhd, htl, rfl⟩

omit B_ext in
/-- Helper for arity-0 non-binding constructors. -/
theorem reads_op0 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {sr : MM0Sort T}
    (htd : T.termSignature tid = some ⟨[], sr.val, ∅⟩)
    (har : termArity? T ⟨[], sr.val, ∅⟩ = some [] := termArity?_regulars (T := T) [] _ _)
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.term tid) sr t) :
    t = .op (.inl ⟨tid, ⟨[], sr.val, ∅⟩, htd, rfl, [], har⟩) .nil := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := []) htd rfl har hr
  cases hcr; cases readsArgs_inv_nil hra; rfl

omit B_ext in
/-- Helper for arity-1 non-binding constructors. -/
theorem reads_op1 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ sr : MM0Sort T}
    (htd : T.termSignature tid = some ⟨[.regular s₁.val ∅], sr.val, ∅⟩)
    (har : termArity? T ⟨[.regular s₁.val ∅], sr.val, ∅⟩ = some [([], s₁)] := termArity?_regulars (T := T) [s₁] _ _)
    {a : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.term tid) a) sr t) :
    ∃ ta, ReadsTerm rm env a s₁ ta ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁)], har⟩) (.cons (bs := []) ta .nil) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, rest, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  cases readsArgs_inv_nil hra1
  exact ⟨ta, h1, rfl⟩

omit B_ext in
/-- Helper for arity-2 non-binding constructors. -/
theorem reads_op2 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ sr : MM0Sort T}
    (htd : T.termSignature tid = some ⟨[.regular s₁.val ∅, .regular s₂.val ∅], sr.val, ∅⟩)
    (har : termArity? T ⟨[.regular s₁.val ∅, .regular s₂.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂)] := termArity?_regulars (T := T) [s₁, s₂] _ _)
    {a b : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.term tid) a) b) sr t) :
    ∃ ta tb, ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb .nil)) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  cases readsArgs_inv_nil hra2
  exact ⟨ta, tb, h1, h2, rfl⟩

omit B_ext in
/-- Helper for arity-3 non-binding constructors. -/
theorem reads_op3 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃)] := termArity?_regulars (T := T) [s₁, s₂, s₃] _ _)
    {a b c : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.term tid) a) b) c) sr t) :
    ∃ ta tb tc, ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc .nil))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  cases readsArgs_inv_nil hra3
  exact ⟨ta, tb, tc, h1, h2, h3, rfl⟩

omit B_ext in
/-- Helper for arity-4 non-binding constructors. -/
theorem reads_op4 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄] _ _)
    {a b c d : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.term tid) a) b) c) d) sr t) :
    ∃ ta tb tc td_,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧
      ReadsTerm rm env c s₃ tc ∧ ReadsTerm rm env d s₄ td_ ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc (.cons (bs := []) td_ .nil)))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  cases readsArgs_inv_nil hra4
  exact ⟨ta, tb, tc, td_, h1, h2, h3, h4, rfl⟩

omit B_ext in
/-- Helper for arity-5 non-binding constructors (`equation`). -/
theorem reads_op5 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ s₅ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅, .regular s₅.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅, .regular s₅.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄, s₅] _ _)
    {a b c d e : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.app (.term tid) a) b) c) d) e) sr t) :
    ∃ ta tb tc td_ te,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      ReadsTerm rm env d s₄ td_ ∧ ReadsTerm rm env e s₅ te ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc (.cons (bs := []) td_ (.cons (bs := []) te .nil))))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d, e]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  obtain ⟨te, r5, h5, hra5, rfl⟩ := readsArgs_inv_cons0 hra4
  cases readsArgs_inv_nil hra5
  exact ⟨ta, tb, tc, td_, te, h1, h2, h3, h4, h5, rfl⟩

omit B_ext in
/-- Helper for arity-6 non-binding constructors (`eq`). -/
theorem reads_op6 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ s₅ s₆ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
             .regular s₅.val ∅, .regular s₆.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
        .regular s₅.val ∅, .regular s₆.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄, s₅, s₆] _ _)
    {a b c d e f : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.app (.app (.term tid) a) b) c) d) e) f) sr t) :
    ∃ ta tb tc td_ te tf,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      ReadsTerm rm env d s₄ td_ ∧ ReadsTerm rm env e s₅ te ∧ ReadsTerm rm env f s₆ tf ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc
          (.cons (bs := []) td_ (.cons (bs := []) te (.cons (bs := []) tf .nil)))))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d, e, f]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  obtain ⟨te, r5, h5, hra5, rfl⟩ := readsArgs_inv_cons0 hra4
  obtain ⟨tf, r6, h6, hra6, rfl⟩ := readsArgs_inv_cons0 hra5
  cases readsArgs_inv_nil hra6
  exact ⟨ta, tb, tc, td_, te, tf, h1, h2, h3, h4, h5, h6, rfl⟩

omit B_ext in
/-- Helper for arity-7 non-binding constructors (`walkParams`). -/
theorem reads_op7 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ s₅ s₆ s₇ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
             .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
        .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄, s₅, s₆, s₇] _ _)
    {a b c d e f g : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.app (.app (.app (.term tid) a) b) c) d) e) f) g) sr t) :
    ∃ ta tb tc td_ te tf tg,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      ReadsTerm rm env d s₄ td_ ∧ ReadsTerm rm env e s₅ te ∧ ReadsTerm rm env f s₆ tf ∧
      ReadsTerm rm env g s₇ tg ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc
          (.cons (bs := []) td_ (.cons (bs := []) te (.cons (bs := []) tf (.cons (bs := []) tg .nil))))))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d, e, f, g]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  obtain ⟨te, r5, h5, hra5, rfl⟩ := readsArgs_inv_cons0 hra4
  obtain ⟨tf, r6, h6, hra6, rfl⟩ := readsArgs_inv_cons0 hra5
  obtain ⟨tg, r7, h7, hra7, rfl⟩ := readsArgs_inv_cons0 hra6
  cases readsArgs_inv_nil hra7
  exact ⟨ta, tb, tc, td_, te, tf, tg, h1, h2, h3, h4, h5, h6, h7, rfl⟩

omit B_ext in
/-- Helper for arity-8 non-binding constructors (`structInfo`). -/
theorem reads_op8 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
             .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅, .regular s₈.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
        .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅, .regular s₈.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇), ([], s₈)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈] _ _)
    {a b c d e f g h : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.app (.app (.app (.app (.term tid) a) b) c) d) e) f) g) h) sr t) :
    ∃ ta tb tc td_ te tf tg th,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      ReadsTerm rm env d s₄ td_ ∧ ReadsTerm rm env e s₅ te ∧ ReadsTerm rm env f s₆ tf ∧
      ReadsTerm rm env g s₇ tg ∧ ReadsTerm rm env h s₈ th ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇), ([], s₈)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc
          (.cons (bs := []) td_ (.cons (bs := []) te (.cons (bs := []) tf (.cons (bs := []) tg (.cons (bs := []) th .nil)))))))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d, e, f, g, h]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  obtain ⟨te, r5, h5, hra5, rfl⟩ := readsArgs_inv_cons0 hra4
  obtain ⟨tf, r6, h6, hra6, rfl⟩ := readsArgs_inv_cons0 hra5
  obtain ⟨tg, r7, h7, hra7, rfl⟩ := readsArgs_inv_cons0 hra6
  obtain ⟨th, r8, h8, hra8, rfl⟩ := readsArgs_inv_cons0 hra7
  cases readsArgs_inv_nil hra8
  exact ⟨ta, tb, tc, td_, te, tf, tg, th, h1, h2, h3, h4, h5, h6, h7, h8, rfl⟩

omit B_ext in
/-- Helper for arity-9 non-binding constructors (`walkFields`, `walkFieldsG`). -/
theorem reads_op9 {B : Frame (mm0Sig T)} {rm : RegMap T B}
    {Γ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Γ}
    {tid : Nat} {s₁ s₂ s₃ s₄ s₅ s₆ s₇ s₈ s₉ sr : MM0Sort T}
    (htd : T.termSignature tid =
      some ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
             .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅, .regular s₈.val ∅,
             .regular s₉.val ∅], sr.val, ∅⟩)
    (har : termArity? T
      ⟨[.regular s₁.val ∅, .regular s₂.val ∅, .regular s₃.val ∅, .regular s₄.val ∅,
        .regular s₅.val ∅, .regular s₆.val ∅, .regular s₇.val ∅, .regular s₈.val ∅,
        .regular s₉.val ∅], sr.val, ∅⟩ =
      some [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇), ([], s₈), ([], s₉)] := termArity?_regulars (T := T) [s₁, s₂, s₃, s₄, s₅, s₆, s₇, s₈, s₉] _ _)
    {a b c d e f g h i : Preterm}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) B.arity) Γ sr}
    (hr : ReadsTerm rm env (.app (.app (.app (.app (.app (.app (.app (.app (.app (.term tid) a) b) c) d) e) f) g) h) i) sr t) :
    ∃ ta tb tc td_ te tf tg th ti,
      ReadsTerm rm env a s₁ ta ∧ ReadsTerm rm env b s₂ tb ∧ ReadsTerm rm env c s₃ tc ∧
      ReadsTerm rm env d s₄ td_ ∧ ReadsTerm rm env e s₅ te ∧ ReadsTerm rm env f s₆ tf ∧
      ReadsTerm rm env g s₇ tg ∧ ReadsTerm rm env h s₈ th ∧ ReadsTerm rm env i s₉ ti ∧
      t = .op (.inl ⟨tid, _, htd, rfl, [([], s₁), ([], s₂), ([], s₃), ([], s₄), ([], s₅), ([], s₆), ([], s₇), ([], s₈), ([], s₉)], har⟩)
        (.cons (bs := []) ta (.cons (bs := []) tb (.cons (bs := []) tc
          (.cons (bs := []) td_ (.cons (bs := []) te (.cons (bs := []) tf (.cons (bs := []) tg (.cons (bs := []) th (.cons (bs := []) ti .nil))))))))) := by
  obtain ⟨_, _, gargs, _, hcr, hra, rfl⟩ := reads_term_head (args := [a, b, c, d, e, f, g, h, i]) htd rfl har hr
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, h1, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, h2, hra2, rfl⟩ := readsArgs_inv_cons0 hra1
  obtain ⟨tc, r3, h3, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  obtain ⟨td_, r4, h4, hra4, rfl⟩ := readsArgs_inv_cons0 hra3
  obtain ⟨te, r5, h5, hra5, rfl⟩ := readsArgs_inv_cons0 hra4
  obtain ⟨tf, r6, h6, hra6, rfl⟩ := readsArgs_inv_cons0 hra5
  obtain ⟨tg, r7, h7, hra7, rfl⟩ := readsArgs_inv_cons0 hra6
  obtain ⟨th, r8, h8, hra8, rfl⟩ := readsArgs_inv_cons0 hra7
  obtain ⟨ti, r9, h9, hra9, rfl⟩ := readsArgs_inv_cons0 hra8
  cases readsArgs_inv_nil hra9
  exact ⟨ta, tb, tc, td_, te, tf, tg, th, ti, h1, h2, h3, h4, h5, h6, h7, h8, h9, rfl⟩

/-! ### Certified constructor & claim-head decoding lemmas (directly against `T`) -/

section Decoders
variable {B : Frame (mm0Sig T)} {rm : RegMap T B}
variable {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
variable (σ : OSLF.Binding.ContextualFamily.Assignment
                (liftFrame B_world B).arity (emptyFrame (S_world T)).arity)

theorem reads_zero {t} (hr : ReadsTerm rm env_v (.term 0) numSort t) :
    denNum (instF σ t) = 0 := by
  have h := reads_op0 (tid := 0) (sr := numSort) (termSig_proj) (hr := hr)
  subst h; exact (denNum.eq_def _).trans rfl

theorem reads_next {a t} (hr : ReadsTerm rm env_v (.app (.term 1) a) numSort t) :
    ∃ ta, ReadsTerm rm env_v a numSort ta ∧ denNum (instF σ t) = denNum (instF σ ta) + 1 := by
  obtain ⟨ta, ha, rfl⟩ := reads_op1 (tid := 1) (s₁ := numSort) (sr := numSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, ha, (denNum.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_base {t} (hr : ReadsTerm rm env_v (.term 8) levelSort t) :
    denLevel (instF σ t) = .zero := by
  have h := reads_op0 (tid := 8) (sr := levelSort) (termSig_proj) (hr := hr)
  subst h; exact (denLevel.eq_def _).trans rfl

theorem reads_param {i t} (hr : ReadsTerm rm env_v (.app (.term 9) i) levelSort t) :
    ∃ ti, ReadsTerm rm env_v i numSort ti ∧ denLevel (instF σ t) = .param (denNum (instF σ ti)) := by
  obtain ⟨ti, hi, rfl⟩ := reads_op1 (tid := 9) (s₁ := numSort) (sr := levelSort)
    (termSig_proj) (hr := hr)
  exact ⟨ti, hi, (denLevel.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_succ {a t} (hr : ReadsTerm rm env_v (.app (.term 10) a) levelSort t) :
    ∃ ta, ReadsTerm rm env_v a levelSort ta ∧ denLevel (instF σ t) = .succ (denLevel (instF σ ta)) := by
  obtain ⟨ta, ha, rfl⟩ := reads_op1 (tid := 10) (s₁ := levelSort) (sr := levelSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, ha, (denLevel.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_join {a b t} (hr : ReadsTerm rm env_v (.app (.app (.term 11) a) b) levelSort t) :
    ∃ ta tb, ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v b levelSort tb ∧
      denLevel (instF σ t) = .max (denLevel (instF σ ta)) (denLevel (instF σ tb)) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (tid := 11) (s₁ := levelSort) (s₂ := levelSort) (sr := levelSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, tb, ha, hb, (denLevel.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_imax {a b t} (hr : ReadsTerm rm env_v (.app (.app (.term 12) a) b) levelSort t) :
    ∃ ta tb, ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v b levelSort tb ∧
      denLevel (instF σ t) = .imax (denLevel (instF σ ta)) (denLevel (instF σ tb)) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (tid := 12) (s₁ := levelSort) (s₂ := levelSort) (sr := levelSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, tb, ha, hb, (denLevel.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_nil {t} (hr : ReadsTerm rm env_v (.term 13) levelsSort t) :
    denLevels (instF σ t) = [] := by
  have h := reads_op0 (tid := 13) (sr := levelsSort) (termSig_proj) (hr := hr)
  subst h; exact (denLevels.eq_def _).trans rfl

theorem reads_cons {a xs t} (hr : ReadsTerm rm env_v (.app (.app (.term 14) a) xs) levelsSort t) :
    ∃ ta txs, ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v xs levelsSort txs ∧
      denLevels (instF σ t) = denLevel (instF σ ta) :: denLevels (instF σ txs) := by
  obtain ⟨ta, txs, ha, hxs, rfl⟩ := reads_op2 (tid := 14) (s₁ := levelSort) (s₂ := levelsSort) (sr := levelsSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, txs, ha, hxs, (denLevels.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_start {t} (hr : ReadsTerm rm env_v (.term 22) maskSort t) :
    denMask (instF σ t) = [] := by
  have h := reads_op0 (tid := 22) (sr := maskSort) (termSig_proj) (hr := hr)
  subst h; exact (denMask.eq_def _).trans rfl

theorem reads_off {m t} (hr : ReadsTerm rm env_v (.app (.term 23) m) maskSort t) :
    ∃ tm, ReadsTerm rm env_v m maskSort tm ∧ denMask (instF σ t) = false :: denMask (instF σ tm) := by
  obtain ⟨tm, hm, rfl⟩ := reads_op1 (tid := 23) (s₁ := maskSort) (sr := maskSort)
    (termSig_proj) (hr := hr)
  exact ⟨tm, hm, (denMask.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_on {m t} (hr : ReadsTerm rm env_v (.app (.term 24) m) maskSort t) :
    ∃ tm, ReadsTerm rm env_v m maskSort tm ∧ denMask (instF σ t) = true :: denMask (instF σ tm) := by
  obtain ⟨tm, hm, rfl⟩ := reads_op1 (tid := 24) (s₁ := maskSort) (sr := maskSort)
    (termSig_proj) (hr := hr)
  exact ⟨tm, hm, (denMask.eq_def _).trans (by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, ↓reduceDIte]; rfl)⟩

theorem reads_push {G x A t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 16) G) x) A) scopeSort t) :
    ∃ tG tx tA, ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v x exprSort tx ∧
      ReadsTerm rm env_v A exprSort tA ∧
      instF σ t = mkFPush (instF σ tG) (instF σ tx) (instF σ tA) := by
  obtain ⟨tG, tx, tA, hG, hx, hA, rfl⟩ := reads_op3 (tid := 16) (s₁ := scopeSort) (s₂ := exprSort)
    (s₃ := exprSort) (sr := scopeSort) (termSig_proj) (hr := hr)
  exact ⟨tG, tx, tA, hG, hx, hA, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFPush]; rfl⟩

theorem reads_univ {a t} (hr : ReadsTerm rm env_v (.app (.term 17) a) exprSort t) :
    ∃ ta, ReadsTerm rm env_v a levelSort ta ∧ instF σ t = mkFUniv (instF σ ta) := by
  obtain ⟨ta, ha, rfl⟩ := reads_op1 (tid := 17) (s₁ := levelSort) (sr := exprSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, ha, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFUniv]; rfl⟩

theorem reads_constant {c ls t} (hr : ReadsTerm rm env_v (.app (.app (.term 18) c) ls) exprSort t) :
    ∃ tc tls, ReadsTerm rm env_v c nameSort tc ∧ ReadsTerm rm env_v ls levelsSort tls ∧
      instF σ t = mkFConst (instF σ tc) (instF σ tls) := by
  obtain ⟨tc, tls, hc, hls, rfl⟩ := reads_op2 (tid := 18) (s₁ := nameSort) (s₂ := levelsSort) (sr := exprSort)
    (termSig_proj) (hr := hr)
  exact ⟨tc, tls, hc, hls, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFConst]; rfl⟩

theorem reads_app {f a t} (hr : ReadsTerm rm env_v (.app (.app (.term 19) f) a) exprSort t) :
    ∃ tf ta, ReadsTerm rm env_v f exprSort tf ∧ ReadsTerm rm env_v a exprSort ta ∧
      instF σ t = mkFApp (instF σ tf) (instF σ ta) := by
  obtain ⟨tf, ta, hf, ha, rfl⟩ := reads_op2 (tid := 19) (s₁ := exprSort) (s₂ := exprSort) (sr := exprSort)
    (termSig_proj) (hr := hr)
  exact ⟨tf, ta, hf, ha, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFApp]; rfl⟩

theorem reads_lam {u : Nat} {A b t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 20) (.var u)) A) b) exprSort t) :
    ∃ tA tb, ReadsTerm rm env_v A exprSort tA ∧
      ReadsTerm rm (VarEnv.cons u exprSort env_v) b exprSort tb ∧
      instF σ t = mkFLam (instF σ tA) (instF σ tb) := by
  have htd : T.termSignature 20 =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ :=
    termSig_proj
  have har : termArity? T
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ =
      some [([], exprSort), ([exprSort], exprSort)] := termArity?_binderExpr
  obtain ⟨bargs, rargs, gargs, hcb, hcr, hra, rfl⟩ :=
    reads_term_head (args := [.var u, A, b]) htd rfl har hr
  have hcb' : bargs = [(0, u, exprSort)] := by
    have hmk : mkSort? T exprSortIdx = some exprSort := mkSort?_val (T := T) exprSort
    simp only [collectBoundArgs, hmk, Bind.bind, Option.bind, Option.some.injEq] at hcb
    exact hcb.symm
  subst hcb'
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨tA, r1, hA, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, hb, hra2, rfl⟩ := readsArgs_inv_cons1 (by decide) hra1
  cases readsArgs_inv_nil hra2
  exact ⟨tA, tb, hA, hb, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFLam]; rfl⟩

theorem reads_pi {u : Nat} {A b t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 21) (.var u)) A) b) exprSort t) :
    ∃ tA tb, ReadsTerm rm env_v A exprSort tA ∧
      ReadsTerm rm (VarEnv.cons u exprSort env_v) b exprSort tb ∧
      instF σ t = mkFPi (instF σ tA) (instF σ tb) := by
  have htd : T.termSignature 21 =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ :=
    termSig_proj
  have har : termArity? T
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ =
      some [([], exprSort), ([exprSort], exprSort)] := termArity?_binderExpr
  obtain ⟨bargs, rargs, gargs, hcb, hcr, hra, rfl⟩ :=
    reads_term_head (args := [.var u, A, b]) htd rfl har hr
  have hcb' : bargs = [(0, u, exprSort)] := by
    have hmk : mkSort? T exprSortIdx = some exprSort := mkSort?_val (T := T) exprSort
    simp only [collectBoundArgs, hmk, Bind.bind, Option.bind, Option.some.injEq] at hcb
    exact hcb.symm
  subst hcb'
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨tA, r1, hA, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, hb, hra2, rfl⟩ := readsArgs_inv_cons1 (by decide) hra1
  cases readsArgs_inv_nil hra2
  exact ⟨tA, tb, hA, hb, by simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFPi]; rfl⟩

theorem reads_proj {tn i s t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 45) tn) i) s) exprSort t) :
    ∃ ttn ti ts, ReadsTerm rm env_v tn nameSort ttn ∧ ReadsTerm rm env_v i numSort ti ∧
      ReadsTerm rm env_v s exprSort ts ∧
      instF σ t = mkFProj (instF σ ttn) (instF σ ti) (instF σ ts) := by
  obtain ⟨ttn, ti, ts, htn, hi, hs, rfl⟩ := reads_op3 (tid := 45) (s₁ := nameSort)
    (s₂ := numSort) (s₃ := exprSort) (sr := exprSort) (termSig_proj) (hr := hr)
  exact ⟨ttn, ti, ts, htn, hi, hs, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFProj]; rfl⟩

theorem reads_enil {t} (hr : ReadsTerm rm env_v (.term 47) exprsSort t) :
    instF σ t = mkFEnil := by
  have h := reads_op0 (tid := 47) (sr := exprsSort) (termSig_proj) (hr := hr)
  subst h; simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFEnil]; rfl

theorem reads_econs {a as t}
    (hr : ReadsTerm rm env_v (.app (.app (.term 48) a) as) exprsSort t) :
    ∃ ta tas, ReadsTerm rm env_v a exprSort ta ∧ ReadsTerm rm env_v as exprsSort tas ∧
      instF σ t = mkFEcons (instF σ ta) (instF σ tas) := by
  obtain ⟨ta, tas, ha, has, rfl⟩ := reads_op2 (tid := 48) (s₁ := exprSort) (s₂ := exprsSort)
    (sr := exprsSort) (termSig_proj) (hr := hr)
  exact ⟨ta, tas, ha, has, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, mkFEcons]; rfl⟩

/-! ### Claim-head (`25..44`) semantic unpacking lemmas -/

variable [X_ext : ProjExtExpr T] [C_ext : ProjExtClaims T]
variable (E : Spec.Env) (eqs : Spec.Equation → Prop)

theorem reads_atBit {m i a t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 25) m) i) a) claimSort t) :
    ∃ tm ti ta, ReadsTerm rm env_v m maskSort tm ∧ ReadsTerm rm env_v i numSort ti ∧
      ReadsTerm rm env_v a levelSort ta ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ b : Bool, (denMask (instF σ tm))[denNum (instF σ ti)]? = some b ∧
          denLevel (instF σ ta) = if b then .succ (.param (denNum (instF σ ti))) else .zero) := by
  obtain ⟨tm, ti, ta, hm, hi, ha, rfl⟩ := reads_op3 (tid := 25) (s₁ := maskSort) (s₂ := numSort)
    (s₃ := levelSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tm, ti, ta, hm, hi, ha, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_vanishes {a t} (hr : ReadsTerm rm env_v (.app (.term 26) a) claimSort t) :
    ∃ ta, ReadsTerm rm env_v a levelSort ta ∧
      (semClaimTerm E eqs (instF σ t) ↔ ∀ ns : List Nat, (denLevel (instF σ ta)).eval ns = 0) := by
  obtain ⟨ta, ha, rfl⟩ := reads_op1 (tid := 26) (s₁ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, ha, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_positive {a t} (hr : ReadsTerm rm env_v (.app (.term 27) a) claimSort t) :
    ∃ ta, ReadsTerm rm env_v a levelSort ta ∧
      (semClaimTerm E eqs (instF σ t) ↔ ∀ ns : List Nat, 0 < (denLevel (instF σ ta)).eval ns) := by
  obtain ⟨ta, ha, rfl⟩ := reads_op1 (tid := 27) (s₁ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, ha, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_successor {a b t} (hr : ReadsTerm rm env_v (.app (.app (.term 28) a) b) claimSort t) :
    ∃ ta tb, ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v b levelSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ ns : List Nat, (denLevel (instF σ tb)).eval ns = (denLevel (instF σ ta)).eval ns + 1) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (tid := 28) (s₁ := levelSort) (s₂ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, tb, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_branch {m a x t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 29) m) a) x) claimSort t) :
    ∃ tm ta tx, ReadsTerm rm env_v m maskSort tm ∧ ReadsTerm rm env_v a levelSort ta ∧
      ReadsTerm rm env_v x levelSort tx ∧
      (semClaimTerm E eqs (instF σ t) ↔
        (denLevel (instF σ ta)).WF (denMask (instF σ tm)).length ∧
        ∀ ns : List Nat, Universe.agrees ns 0 (denMask (instF σ tm)) →
          (denLevel (instF σ tx)).eval (ns.map Nat.pred) = (denLevel (instF σ ta)).eval ns) := by
  obtain ⟨tm, ta, tx, hm, ha, hx, rfl⟩ := reads_op3 (tid := 29) (s₁ := maskSort) (s₂ := levelSort)
    (s₃ := levelSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tm, ta, tx, hm, ha, hx, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_le {a b t} (hr : ReadsTerm rm env_v (.app (.app (.term 30) a) b) claimSort t) :
    ∃ ta tb, ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v b levelSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ ns : List Nat, (denLevel (instF σ ta)).eval ns ≤ (denLevel (instF σ tb)).eval ns) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (tid := 30) (s₁ := levelSort) (s₂ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, tb, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_split {k m a b t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 31) k) m) a) b) claimSort t) :
    ∃ tk tm ta tb, ReadsTerm rm env_v k numSort tk ∧ ReadsTerm rm env_v m maskSort tm ∧
      ReadsTerm rm env_v a levelSort ta ∧ ReadsTerm rm env_v b levelSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        (denLevel (instF σ ta)).WF (denNum (instF σ tk) + (denMask (instF σ tm)).length) ∧
        (denLevel (instF σ tb)).WF (denNum (instF σ tk) + (denMask (instF σ tm)).length) ∧
        ∀ ns : List Nat, Universe.agrees ns (denNum (instF σ tk)) (denMask (instF σ tm)) →
          (denLevel (instF σ ta)).eval ns = (denLevel (instF σ tb)).eval ns) := by
  obtain ⟨tk, tm, ta, tb, hk, hm, ha, hb, rfl⟩ := reads_op4 (tid := 31) (s₁ := numSort)
    (s₂ := maskSort) (s₃ := levelSort) (s₄ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tk, tm, ta, tb, hk, hm, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_equiv {n a b t} (hr : ReadsTerm rm env_v (.app (.app (.app (.term 32) n) a) b) claimSort t) :
    ∃ tn ta tb, ReadsTerm rm env_v n numSort tn ∧ ReadsTerm rm env_v a levelSort ta ∧
      ReadsTerm rm env_v b levelSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        (denLevel (instF σ ta)).WF (denNum (instF σ tn)) ∧
        (denLevel (instF σ tb)).WF (denNum (instF σ tn)) ∧
        denLevel (instF σ ta) ≈ denLevel (instF σ tb)) := by
  obtain ⟨tn, ta, tb, hn, ha, hb, rfl⟩ := reads_op3 (tid := 32) (s₁ := numSort) (s₂ := levelSort)
    (s₃ := levelSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tn, ta, tb, hn, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_below {i n t} (hr : ReadsTerm rm env_v (.app (.app (.term 33) i) n) claimSort t) :
    ∃ ti tn, ReadsTerm rm env_v i numSort ti ∧ ReadsTerm rm env_v n numSort tn ∧
      (semClaimTerm E eqs (instF σ t) ↔ denNum (instF σ ti) < denNum (instF σ tn)) := by
  obtain ⟨ti, tn, hi, hn, rfl⟩ := reads_op2 (tid := 33) (s₁ := numSort) (s₂ := numSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ti, tn, hi, hn, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_sameLevels {n k xs ys t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 34) n) k) xs) ys) claimSort t) :
    ∃ tn tk txs tys, ReadsTerm rm env_v n numSort tn ∧ ReadsTerm rm env_v k numSort tk ∧
      ReadsTerm rm env_v xs levelsSort txs ∧ ReadsTerm rm env_v ys levelsSort tys ∧
      (semClaimTerm E eqs (instF σ t) ↔
        (denLevels (instF σ txs)).length = denNum (instF σ tk) ∧
        (denLevels (instF σ tys)).length = denNum (instF σ tk) ∧
        (∀ l ∈ denLevels (instF σ txs), l.WF (denNum (instF σ tn))) ∧
        (∀ l ∈ denLevels (instF σ tys), l.WF (denNum (instF σ tn))) ∧
        List.Forall₂ (· ≈ ·) (denLevels (instF σ txs)) (denLevels (instF σ tys))) := by
  obtain ⟨tn, tk, txs, tys, hn, hk, hxs, hys, rfl⟩ := reads_op4 (tid := 34) (s₁ := numSort)
    (s₂ := numSort) (s₃ := levelsSort) (s₄ := levelsSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tn, tk, txs, tys, hn, hk, hxs, hys, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_select {xs i a t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 35) xs) i) a) claimSort t) :
    ∃ txs ti ta, ReadsTerm rm env_v xs levelsSort txs ∧ ReadsTerm rm env_v i numSort ti ∧
      ReadsTerm rm env_v a levelSort ta ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denLevel (instF σ ta) = (denLevels (instF σ txs)).getD (denNum (instF σ ti)) .zero) := by
  obtain ⟨txs, ti, ta, hxs, hi, ha, rfl⟩ := reads_op3 (tid := 35) (s₁ := levelsSort) (s₂ := numSort)
    (s₃ := levelSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨txs, ti, ta, hxs, hi, ha, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_inst {xs a b t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 36) xs) a) b) claimSort t) :
    ∃ txs ta tb, ReadsTerm rm env_v xs levelsSort txs ∧ ReadsTerm rm env_v a levelSort ta ∧
      ReadsTerm rm env_v b levelSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denLevel (instF σ tb) = (denLevel (instF σ ta)).inst (denLevels (instF σ txs))) := by
  obtain ⟨txs, ta, tb, hxs, ha, hb, rfl⟩ := reads_op3 (tid := 36) (s₁ := levelsSort) (s₂ := levelSort)
    (s₃ := levelSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨txs, ta, tb, hxs, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_instList {xs ys zs t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 37) xs) ys) zs) claimSort t) :
    ∃ txs tys tzs, ReadsTerm rm env_v xs levelsSort txs ∧ ReadsTerm rm env_v ys levelsSort tys ∧
      ReadsTerm rm env_v zs levelsSort tzs ∧
      (semClaimTerm E eqs (instF σ t) ↔
        denLevels (instF σ tzs) = (denLevels (instF σ tys)).map (·.inst (denLevels (instF σ txs)))) := by
  obtain ⟨txs, tys, tzs, hxs, hys, hzs, rfl⟩ := reads_op3 (tid := 37) (s₁ := levelsSort)
    (s₂ := levelsSort) (s₃ := levelsSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨txs, tys, tzs, hxs, hys, hzs, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_instExpr {ls a b t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 38) ls) a) b) claimSort t) :
    ∃ tls ta tb, ReadsTerm rm env_v ls levelsSort tls ∧ ReadsTerm rm env_v a exprSort ta ∧
      ReadsTerm rm env_v b exprSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ρ : GScope Γ) (e : Spec.Expr),
          EvalExpr ρ (instF σ ta) e → EvalExpr ρ (instF σ tb) (e.instL (denLevels (instF σ tls)))) := by
  obtain ⟨tls, ta, tb, hls, ha, hb, rfl⟩ := reads_op3 (tid := 38) (s₁ := levelsSort) (s₂ := exprSort)
    (s₃ := exprSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tls, ta, tb, hls, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_subst {u : Nat} {a b r t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 39) (.var u)) a) b) r) claimSort t) :
    ∃ ta tb tr, ReadsTerm rm env_v a exprSort ta ∧
      ReadsTerm rm (VarEnv.cons u exprSort env_v) b exprSort tb ∧
      ReadsTerm rm env_v r exprSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔ instF σ tr = subst0 (instF σ ta) (instF σ tb)) := by
  have htd : T.termSignature 39 =
      some ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0},
             .regular exprSortIdx ∅], claimSortIdx, ∅⟩ := termSig_proj
  have har : termArity? T
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx ∅], claimSortIdx, ∅⟩ =
      some [([], exprSort), ([exprSort], exprSort), ([], exprSort)] := by
    unfold termArity?
    simp only [List.foldr_cons, List.foldr_nil]
    have hb0 : boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅] ∅ = [] := by
      unfold boundDeps; decide
    have hb1 : boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅] {0} = [0] := by
      unfold boundDeps; decide
    rw [hb0, hb1]
    have hmk : mkSort? T exprSortIdx = some exprSort := mkSort?_val (T := T) exprSort
    simp only [positionsSorts?, List.mapM_nil, List.mapM_cons, List.getElem?_cons_zero,
      Binder.sort, hmk, Bind.bind, Option.bind, Pure.pure]
  obtain ⟨bargs, rargs, gargs, hcb, hcr, hra, rfl⟩ :=
    reads_term_head (args := [.var u, a, b, r]) htd rfl har hr
  have hcb' : bargs = [(0, u, exprSort)] := by
    have hmk : mkSort? T exprSortIdx = some exprSort := mkSort?_val (T := T) exprSort
    simp only [collectBoundArgs, hmk, Bind.bind, Option.bind, Option.some.injEq] at hcb
    exact hcb.symm
  subst hcb'
  simp only [collectRegularArgs, Bind.bind, Option.bind, Option.some.injEq] at hcr; subst hcr
  obtain ⟨ta, r1, ha, hra1, rfl⟩ := readsArgs_inv_cons0 hra
  obtain ⟨tb, r2, hb, hra2, rfl⟩ := readsArgs_inv_cons1 (by decide) hra1
  obtain ⟨tr, r3, hrr, hra3, rfl⟩ := readsArgs_inv_cons0 hra2
  cases readsArgs_inv_nil hra3
  exact ⟨ta, tb, tr, ha, hb, hrr, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_has {w c k A t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 40) w) c) k) A) claimSort t) :
    ∃ tw tc tk tA, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v c nameSort tc ∧
      ReadsTerm rm env_v k numSort tk ∧ ReadsTerm rm env_v A exprSort tA ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (nm : Lean.Name) (ci : Spec.ConstInfo),
          denName (instF σ tc) = SemName.embed nm ∧ E.lookup nm = some ci ∧
          Spec.constAllowed .safe ci ∧ ci.uvars = denNum (instF σ tk) ∧
          ci.type.ClosedN 0 ∧ ci.type.LevelWF ci.uvars ∧
          ∀ ρ : GScope Γ, EvalExpr ρ (instF σ tA) ci.type) := by
  obtain ⟨tw, tc, tk, tA, hw, hc, hk, hA, rfl⟩ := reads_op4 (tid := 40) (s₁ := worldSort)
    (s₂ := nameSort) (s₃ := numSort) (s₄ := exprSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tw, tc, tk, tA, hw, hc, hk, hA, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_equation {w k a b T t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.term 41) w) k) a) b) T) claimSort t) :
    ∃ tw tk ta tb tT, ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v k numSort tk ∧
      ReadsTerm rm env_v a exprSort ta ∧ ReadsTerm rm env_v b exprSort tb ∧
      ReadsTerm rm env_v T exprSort tT ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (ea eb eT : Spec.Expr),
          ea.ClosedN 0 ∧ eb.ClosedN 0 ∧ eT.ClosedN 0 ∧
          (∀ ρ : GScope Γ, EvalExpr ρ (instF σ ta) ea) ∧
          (∀ ρ : GScope Γ, EvalExpr ρ (instF σ tb) eb) ∧
          (∀ ρ : GScope Γ, EvalExpr ρ (instF σ tT) eT) ∧
          ((∃ (c : Lean.Name) (ci : Spec.ConstInfo),
              E.lookup c = some ci ∧ Spec.constAllowed .safe ci ∧
              ci.uvars = denNum (instF σ tk) ∧ ci.deltaValue? = some eb ∧
              ea = .const c (VLevel.params ci.uvars) ∧ ci.type = eT ∧
              ci.type.LevelWF ci.uvars ∧ eb.LevelWF ci.uvars) ∨
           (∃ df : Spec.Equation,
              eqs df ∧ Spec.eqAllowed .safe df ∧ df.uvars = denNum (instF σ tk) ∧
              df.lhs = ea ∧ df.rhs = eb ∧ df.type = eT ∧
              df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars))) := by
  obtain ⟨tw, tk, ta, tb, tT, hw, hk, ha, hb, hT, rfl⟩ := reads_op5 (tid := 41) (s₁ := worldSort)
    (s₂ := numSort) (s₃ := exprSort) (s₄ := exprSort) (s₅ := exprSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tw, tk, ta, tb, tT, hw, hk, ha, hb, hT, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_lookup {G x A t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 42) G) x) A) claimSort t) :
    ∃ tG tx tA, ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v x exprSort tx ∧
      ReadsTerm rm env_v A exprSort tA ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ),
          ReadsScope (instF σ tG) ΓL ρ →
          ∃ (i : Nat) (eA : Spec.Expr),
            EvalExpr ρ (instF σ tx) (.bvar i) ∧ EvalExpr ρ (instF σ tA) eA ∧ Spec.LocalTyLookup ΓL i eA) := by
  obtain ⟨tG, tx, tA, hG, hx, hA, rfl⟩ := reads_op3 (tid := 42) (s₁ := scopeSort) (s₂ := exprSort)
    (s₃ := exprSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tG, tx, tA, hG, hx, hA, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_eq {w n G a b A t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 43) w) n) G) a) b) A) claimSort t) :
    ∃ tw tn tG ta tb tA,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v a exprSort ta ∧
      ReadsTerm rm env_v b exprSort tb ∧ ReadsTerm rm env_v A exprSort tA ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ),
          ReadsScope (instF σ tG) ΓL ρ →
          ∃ (ea eb eA : Spec.Expr),
            EvalExpr ρ (instF σ ta) ea ∧ EvalExpr ρ (instF σ tb) eb ∧
            EvalExpr ρ (instF σ tA) eA ∧ Spec.TypedDefEq true .strictNeverZero E eqs (denNum (instF σ tn)) .safe ΓL ea eb eA) := by
  obtain ⟨tw, tn, tG, ta, tb, tA, hw, hn, hG, ha, hb, hA, rfl⟩ := reads_op6 (tid := 43)
    (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := exprSort) (s₅ := exprSort)
    (s₆ := exprSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tw, tn, tG, ta, tb, tA, hw, hn, hG, ha, hb, hA, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_alpha {a b t}
    (hr : ReadsTerm rm env_v (.app (.app (.term 44) a) b) claimSort t) :
    ∃ ta tb, ReadsTerm rm env_v a exprSort ta ∧ ReadsTerm rm env_v b exprSort tb ∧
      (semClaimTerm E eqs (instF σ t) ↔ instF σ ta = instF σ tb) := by
  obtain ⟨ta, tb, ha, hb, rfl⟩ := reads_op2 (tid := 44) (s₁ := exprSort) (s₂ := exprSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ta, tb, ha, hb, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_fstep {w n G r P t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.term 46) w) n) G) r) P) claimSort t) :
    ∃ tw tn tG tr tP,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v r exprSort tr ∧
      ReadsTerm rm env_v P exprSort tP ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (er : Spec.Expr),
          ReadsScope (instF σ tG) ΓL ρ → EvalExpr ρ (instF σ tr) er →
          ∃ (eD eB : Spec.Expr), er = .forallE eD eB ∧ EvalExpr ρ (instF σ tP) er ∧
            (eB.hasLooseBVar 0 = true →
              Spec.TypedDefEq true .strictNeverZero E eqs (denNum (instF σ tn)) .safe ΓL
                eD eD (.sort .zero))) := by
  obtain ⟨tw, tn, tG, tr, tP, hw, hn, hG, hr', hP, rfl⟩ := reads_op5 (tid := 46)
    (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := exprSort) (s₅ := exprSort)
    (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tw, tn, tG, tr, tP, hw, hn, hG, hr', hP, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_appList {k h as r t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.term 49) k) h) as) r) claimSort t) :
    ∃ tk th tas tr,
      ReadsTerm rm env_v k numSort tk ∧ ReadsTerm rm env_v h exprSort th ∧
      ReadsTerm rm env_v as exprsSort tas ∧ ReadsTerm rm env_v r exprSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ρ : GScope Γ) (er : Spec.Expr),
          EvalExpr ρ (instF σ tr) er →
          ∃ (eh : Spec.Expr) (exs : List Spec.Expr),
            EvalExpr ρ (instF σ th) eh ∧ EvalExprs ρ (instF σ tas) exs ∧
            exs.length = denNum (instF σ tk) ∧ er = eh.appN exs) := by
  obtain ⟨tk, th, tas, tr, hk, hh, has, hr', rfl⟩ := reads_op4 (tid := 49)
    (s₁ := numSort) (s₂ := exprSort) (s₃ := exprsSort) (s₄ := exprSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tk, th, tas, tr, hk, hh, has, hr', by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_nthExpr {i as v t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.term 50) i) as) v) claimSort t) :
    ∃ ti tas tv,
      ReadsTerm rm env_v i numSort ti ∧ ReadsTerm rm env_v as exprsSort tas ∧
      ReadsTerm rm env_v v exprSort tv ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ρ : GScope Γ) (exs : List Spec.Expr),
          EvalExprs ρ (instF σ tas) exs →
          ∃ ev : Spec.Expr, EvalExpr ρ (instF σ tv) ev ∧ exs[denNum (instF σ ti)]? = some ev) := by
  obtain ⟨ti, tas, tv, hi, has, hv, rfl⟩ := reads_op3 (tid := 50)
    (s₁ := numSort) (s₂ := exprsSort) (s₃ := exprSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨ti, tas, tv, hi, has, hv, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_appProjs {tn e j nF h r t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 51) tn) e) j) nF) h) r) claimSort t) :
    ∃ ttn te tj tnF th tr,
      ReadsTerm rm env_v tn nameSort ttn ∧ ReadsTerm rm env_v e exprSort te ∧
      ReadsTerm rm env_v j numSort tj ∧ ReadsTerm rm env_v nF numSort tnF ∧
      ReadsTerm rm env_v h exprSort th ∧ ReadsTerm rm env_v r exprSort tr ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ρ : GScope Γ) (nm : Lean.Name) (ee er : Spec.Expr),
          denName (instF σ ttn) = SemName.embed nm → EvalExpr ρ (instF σ te) ee → EvalExpr ρ (instF σ tr) er →
          ∃ eh : Spec.Expr,
            denNum (instF σ tj) ≤ denNum (instF σ tnF) ∧ EvalExpr ρ (instF σ th) eh ∧
            er = eh.appN ((List.range (denNum (instF σ tnF) - denNum (instF σ tj))).map
              fun k => .proj nm (denNum (instF σ tj) + k) ee)) := by
  obtain ⟨ttn, te, tj, tnF, th, tr, htn, he, hj, hnF, hh, hr', rfl⟩ := reads_op6 (tid := 51)
    (s₁ := nameSort) (s₂ := exprSort) (s₃ := numSort) (s₄ := numSort) (s₅ := exprSort)
    (s₆ := exprSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨ttn, te, tj, tnF, th, tr, htn, he, hj, hnF, hh, hr', by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_structInfo {w tn ctor nL nP nI nF ctorTy lT t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.app (.app (.term 52) w) tn)
      ctor) nL) nP) nI) nF) ctorTy) lT) claimSort t) :
    ∃ tw ttn tctor tnL tnP tnI tnF tctorTy tlT,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v tn nameSort ttn ∧
      ReadsTerm rm env_v ctor nameSort tctor ∧ ReadsTerm rm env_v nL numSort tnL ∧
      ReadsTerm rm env_v nP numSort tnP ∧ ReadsTerm rm env_v nI numSort tnI ∧
      ReadsTerm rm env_v nF numSort tnF ∧ ReadsTerm rm env_v ctorTy exprSort tctorTy ∧
      ReadsTerm rm env_v lT levelSort tlT ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (nmT nmC : Lean.Name) (ΓT ΔC : List Spec.Expr) (BC : Spec.Expr) (nN : Nat)
          (allNms : List Lean.Name) (isRec isRefl uInd uCtor : Bool),
          denName (instF σ ttn) = SemName.embed nmT ∧ denName (instF σ tctor) = SemName.embed nmC ∧
          E.lookup nmT = some (.inductInfo nmT (denNum (instF σ tnL))
            (Spec.Expr.forallTel ΓT (.sort (denLevel (instF σ tlT)))) (denNum (instF σ tnP))
            (denNum (instF σ tnI)) nN allNms [nmC] isRec isRefl uInd) ∧
          E.lookup nmC = some (.ctorInfo nmC (denNum (instF σ tnL)) (Spec.Expr.forallTel ΔC BC) nmT
            0 (denNum (instF σ tnP)) (denNum (instF σ tnF)) uCtor) ∧
          ΓT.length = denNum (instF σ tnP) + denNum (instF σ tnI) ∧
          ΔC.length = denNum (instF σ tnP) + denNum (instF σ tnF) ∧
          (Spec.Expr.forallTel ΔC BC).ClosedN 0 ∧
          (Spec.Expr.forallTel ΔC BC).LevelWF (denNum (instF σ tnL)) ∧
          ∀ ρ : GScope Γ, EvalExpr ρ (instF σ tctorTy) (Spec.Expr.forallTel ΔC BC)) := by
  obtain ⟨tw, ttn, tctor, tnL, tnP, tnI, tnF, tctorTy, tlT, hw, htn, hctor, hnL, hnP, hnI, hnF,
      hctorTy, hlT, rfl⟩ :=
    reads_op9 (tid := 52) (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := numSort)
      (s₅ := numSort) (s₆ := numSort) (s₇ := numSort) (s₈ := exprSort) (s₉ := levelSort)
      (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tw, ttn, tctor, tnL, tnP, tnI, tnF, tctorTy, tlT, hw, htn, hctor, hnL, hnP, hnI, hnF,
    hctorTy, hlT, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_structEtaInfo {w tn ctor nL nP nF t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 53) w) tn) ctor) nL) nP) nF) claimSort t) :
    ∃ tw ttn tctor tnL tnP tnF,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v tn nameSort ttn ∧
      ReadsTerm rm env_v ctor nameSort tctor ∧ ReadsTerm rm env_v nL numSort tnL ∧
      ReadsTerm rm env_v nP numSort tnP ∧ ReadsTerm rm env_v nF numSort tnF ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∃ (nmT nmC : Lean.Name) (ΓT ΔC : List Spec.Expr) (lT : VLevel) (BC : Spec.Expr) (nN : Nat)
          (allNms : List Lean.Name) (isRefl uInd uCtor : Bool),
          denName (instF σ ttn) = SemName.embed nmT ∧ denName (instF σ tctor) = SemName.embed nmC ∧
          E.lookup nmT = some (.inductInfo nmT (denNum (instF σ tnL))
            (Spec.Expr.forallTel ΓT (.sort lT)) (denNum (instF σ tnP)) 0 nN allNms [nmC] false
            isRefl uInd) ∧
          E.lookup nmC = some (.ctorInfo nmC (denNum (instF σ tnL)) (Spec.Expr.forallTel ΔC BC) nmT
            0 (denNum (instF σ tnP)) (denNum (instF σ tnF)) uCtor) ∧
          ΓT.length = denNum (instF σ tnP) ∧
          ΔC.length = denNum (instF σ tnP) + denNum (instF σ tnF)) := by
  obtain ⟨tw, ttn, tctor, tnL, tnP, tnF, hw, htn, hctor, hnL, hnP, hnF, rfl⟩ :=
    reads_op6 (tid := 53) (s₁ := worldSort) (s₂ := nameSort) (s₃ := nameSort) (s₄ := numSort)
      (s₅ := numSort) (s₆ := numSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tw, ttn, tctor, tnL, tnP, tnF, hw, htn, hctor, hnL, hnP, hnF, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_walkParams {w n G k ps r rOut t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.term 54) w) n) G) k) ps) r) rOut) claimSort t) :
    ∃ tw tn tG tk tps tr trOut,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v k numSort tk ∧
      ReadsTerm rm env_v ps exprsSort tps ∧ ReadsTerm rm env_v r exprSort tr ∧
      ReadsTerm rm env_v rOut exprSort trOut ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (eps : List Spec.Expr) (er : Spec.Expr),
          ReadsScope (instF σ tG) ΓL ρ → EvalExprs ρ (instF σ tps) eps → EvalExpr ρ (instF σ tr) er →
          eps.length = denNum (instF σ tk) ∧
          ∃ erOut : Spec.Expr, EvalExpr ρ (instF σ trOut) erOut ∧
            WalkTrace false E eqs (denNum (instF σ tn)) ΓL eps er erOut) := by
  obtain ⟨tw, tn, tG, tk, tps, tr, trOut, hw, hn, hG, hk, hps, hr', hrOut, rfl⟩ :=
    reads_op7 (tid := 54) (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := numSort)
      (s₅ := exprsSort) (s₆ := exprSort) (s₇ := exprSort) (sr := claimSort)
      (termSig_proj) (hr := hr)
  exact ⟨tw, tn, tG, tk, tps, tr, trOut, hw, hn, hG, hk, hps, hr', hrOut, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_walkFields {w n G tn s j i r rOut t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.app (.app (.term 55) w) n) G) tn) s) j) i) r) rOut) claimSort t) :
    ∃ tw tn_ tG ttn ts tj ti tr trOut,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn_ ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v tn nameSort ttn ∧
      ReadsTerm rm env_v s exprSort ts ∧ ReadsTerm rm env_v j numSort tj ∧
      ReadsTerm rm env_v i numSort ti ∧ ReadsTerm rm env_v r exprSort tr ∧
      ReadsTerm rm env_v rOut exprSort trOut ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (nm : Lean.Name) (es er : Spec.Expr),
          ReadsScope (instF σ tG) ΓL ρ → denName (instF σ ttn) = SemName.embed nm →
          EvalExpr ρ (instF σ ts) es → EvalExpr ρ (instF σ tr) er →
          denNum (instF σ tj) ≤ denNum (instF σ ti) ∧
          ∃ erOut : Spec.Expr, EvalExpr ρ (instF σ trOut) erOut ∧
            WalkTrace false E eqs (denNum (instF σ tn_)) ΓL
              ((List.range (denNum (instF σ ti) - denNum (instF σ tj))).map
                fun k => .proj nm (denNum (instF σ tj) + k) es)
              er erOut) := by
  obtain ⟨tw, tn_, tG, ttn, ts, tj, ti, tr, trOut, hw, hn, hG, htn, hs, hj, hi, hr', hrOut, rfl⟩ :=
    reads_op9 (tid := 55) (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := nameSort)
      (s₅ := exprSort) (s₆ := numSort) (s₇ := numSort) (s₈ := exprSort) (s₉ := exprSort) (sr := claimSort)
      (termSig_proj) (hr := hr)
  exact ⟨tw, tn_, tG, ttn, ts, tj, ti, tr, trOut, hw, hn, hG, htn, hs, hj, hi, hr', hrOut, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_walkFieldsG {w n G tn s j i r rOut t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.app (.app (.app (.term 56) w) n) G) tn) s) j) i) r) rOut) claimSort t) :
    ∃ tw tn_ tG ttn ts tj ti tr trOut,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn_ ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v tn nameSort ttn ∧
      ReadsTerm rm env_v s exprSort ts ∧ ReadsTerm rm env_v j numSort tj ∧
      ReadsTerm rm env_v i numSort ti ∧ ReadsTerm rm env_v r exprSort tr ∧
      ReadsTerm rm env_v rOut exprSort trOut ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (nm : Lean.Name) (es er : Spec.Expr),
          ReadsScope (instF σ tG) ΓL ρ → denName (instF σ ttn) = SemName.embed nm →
          EvalExpr ρ (instF σ ts) es → EvalExpr ρ (instF σ tr) er →
          denNum (instF σ tj) ≤ denNum (instF σ ti) ∧
          ∃ erOut : Spec.Expr, EvalExpr ρ (instF σ trOut) erOut ∧
            WalkTrace true E eqs (denNum (instF σ tn_)) ΓL
              ((List.range (denNum (instF σ ti) - denNum (instF σ tj))).map
                fun k => .proj nm (denNum (instF σ tj) + k) es)
              er erOut) := by
  obtain ⟨tw, tn_, tG, ttn, ts, tj, ti, tr, trOut, hw, hn, hG, htn, hs, hj, hi, hr', hrOut, rfl⟩ :=
    reads_op9 (tid := 56) (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := nameSort)
      (s₅ := exprSort) (s₆ := numSort) (s₇ := numSort) (s₈ := exprSort) (s₉ := exprSort) (sr := claimSort)
      (termSig_proj) (hr := hr)
  exact ⟨tw, tn_, tG, ttn, ts, tj, ti, tr, trOut, hw, hn, hG, htn, hs, hj, hi, hr', hrOut, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_walkArgs {w n G as r rOut t}
    (hr : ReadsTerm rm env_v (.app (.app (.app (.app (.app (.app (.term 58) w) n) G) as) r) rOut)
      claimSort t) :
    ∃ tw tn tG tas tr trOut,
      ReadsTerm rm env_v w worldSort tw ∧ ReadsTerm rm env_v n numSort tn ∧
      ReadsTerm rm env_v G scopeSort tG ∧ ReadsTerm rm env_v as exprsSort tas ∧
      ReadsTerm rm env_v r exprSort tr ∧ ReadsTerm rm env_v rOut exprSort trOut ∧
      (semClaimTerm E eqs (instF σ t) ↔
        ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (eas : List Spec.Expr) (er : Spec.Expr),
          ReadsScope (instF σ tG) ΓL ρ → EvalExprs ρ (instF σ tas) eas →
          EvalExpr ρ (instF σ tr) er →
          ∃ erOut : Spec.Expr, EvalExpr ρ (instF σ trOut) erOut ∧
            ArgTrace E eqs (denNum (instF σ tn)) ΓL eas er erOut) := by
  obtain ⟨tw, tn, tG, tas, tr, trOut, hw, hn, hG, has, hr', hrOut, rfl⟩ :=
    reads_op6 (tid := 58) (s₁ := worldSort) (s₂ := numSort) (s₃ := scopeSort) (s₄ := exprsSort)
      (s₅ := exprSort) (s₆ := exprSort) (sr := claimSort) (termSig_proj) (hr := hr)
  exact ⟨tw, tn, tG, tas, tr, trOut, hw, hn, hG, has, hr', hrOut, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

theorem reads_neverZero {l t} (hr : ReadsTerm rm env_v (.app (.term 57) l) claimSort t) :
    ∃ tl, ReadsTerm rm env_v l levelSort tl ∧
      (semClaimTerm E eqs (instF σ t) ↔ Spec.levelNeverZero (denLevel (instF σ tl)) = true) := by
  obtain ⟨tl, hl, rfl⟩ := reads_op1 (tid := 57) (s₁ := levelSort) (sr := claimSort)
    (termSig_proj) (hr := hr)
  exact ⟨tl, hl, by
    simp only [instF, liftRuleTerm, liftRuleArgs, instantiate, instantiateArgs, semClaimTerm]; rfl⟩

end Decoders

/-! ### Generic `AxiomSoundAt` unpacker (`unpackAx`) directly against `ProjSpecTables.T` -/

theorem ax_eq_axOf {id : Nat} {ax : TheoremDecl} (hid : id < 109 := by decide)
    (hax : T.theoremSignature id = some ax) :
    ax = axOf id := by
  have h := (B_ext.thm_ext id hid).trans (leanProjTheory_thm_eq_axOf ⟨id, hid⟩)
  rw [hax] at h; exact Option.some.inj h

section UnpackAndAxioms
variable [X_ext : ProjExtExpr T] [C_ext : ProjExtClaims T]

private theorem unpackPremJ {E : Spec.Env} {eqs : Spec.Equation → Prop} {F : Frame (mm0Sig T)}
    {Γ : Ctx (mm0Sig T)}
    {σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity}
    {rm : RegMap T F} {env_v : VarEnv (mm0Sig T) Γ} {h : Preterm}
    (pJ : Judgment (mm0JudgeArity T) F)
    (hp : ∃ t, pJ = ⟨pJ.head, Γ, .cons t .nil⟩ ∧ ReadsTerm rm env_v h pJ.head.val t)
    (hpSem : semJudgment E eqs ((liftRuleJudgment (B := B_world) pJ).instantiate σ)) :
    ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Γ claimSort,
      ReadsTerm rm env_v h claimSort tH ∧ semClaimTerm E eqs (instF σ tH) := by
  rcases pJ with ⟨hd, ΓP, argsP⟩
  have hhd : hd = claimHead := mm0Head_eq_claimHead hd
  subst hhd
  obtain ⟨t, hpeq, hread⟩ := hp
  have hctx : ΓP = Γ := congrArg Judgment.context hpeq
  subst hctx
  dsimp only at t hpeq hread
  cases hpeq
  exact ⟨t, hread, hpSem⟩

/-- Unpack any `AxiomSoundAt` obligation into its concrete `regEntries`, `σ'`, conclusion `ReadsTerm`,
and indexed hypothesis semantics `∀ i : Fin ax.hypotheses.length, ...`. -/
theorem unpackAx {E : Spec.Env} {eqs : Spec.Equation → Prop} {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ} {hHead : MM0Head T}
    (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world T)).arity)
    (hprems : ∀ p ∈ (liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ)) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T))
      (_ : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
      (σ' : OSLF.Binding.ContextualFamily.Assignment
              (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
      (tC : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort),
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) ax.conclusion claimSort tC ∧
      (∀ i : Fin ax.hypotheses.length,
        ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort,
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) ax.hypotheses[i] claimSort tH ∧
          semClaimTerm E eqs (instF σ' tH)) ∧
      (semClaimTerm E eqs (instF σ' tC) →
        semJudgment E eqs ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)) := by
  have hok : axiomRule? T ax Γ assign.bMap hHead =
      some ((axiomRule? T ax Γ assign.bMap hHead).get ok) :=
    (Option.some_get ok).symm
  generalize hrule : (axiomRule? T ax Γ assign.bMap hHead).get ok = rule at σ hprems hok ⊢
  obtain ⟨u⟩ := unpackAxiomRule hok
  rcases u with ⟨regEntries, hre, hfeq, tC, hceq, premsF, hpeq, hreadC, hhyps⟩
  have hHeadEq : hHead = claimHead := mm0Head_eq_claimHead hHead
  subst hHeadEq
  cases rule with
  | mk F ps concl =>
      clear hrule hok
      dsimp only at hfeq hceq hpeq σ hprems ⊢
      subst hfeq
      refine ⟨regEntries, hre, σ, tC, hreadC, ?_, ?_⟩
      · intro i
        have hlen := hhyps.length_eq
        have hiP : i.val < premsF.length := by rw [hlen]; exact i.isLt
        have hpair := (List.forall₂_iff_get.mp hhyps).2 i.val hiP i.isLt
        simp only [List.get_eq_getElem] at hpair
        rw [hpeq] at hprems
        have hpSem := hprems (liftRuleJudgment (B := B_world) premsF[i.val])
          (List.mem_map.mpr ⟨premsF[i.val], List.getElem_mem hiP, rfl⟩)
        exact unpackPremJ premsF[i.val] hpair hpSem
      · intro hC
        simp only [liftRule]
        rw [hceq]
        exact hC

private theorem fin_forall_cast {α : Type} {P : α → Prop} {l₁ l₂ : List α} (h : l₁ = l₂)
    (hf : ∀ i : Fin l₁.length, P l₁[i]) : ∀ i : Fin l₂.length, P l₂[i] := by
  subst h; exact hf

/-- Fast certified `AxiomSoundAt` unpacker that keeps `ax` opaque in `axRegMap`/`axEnv0` while
exposing `(axOf id).conclusion` and `(axOf id).hypotheses` directly from `ProjSpecTables.leanProjDecls`. -/
theorem unpackAxId {E : Spec.Env} {eqs : Spec.Equation → Prop} {id : Nat} {ax : TheoremDecl}
    (hax : T.theoremSignature id = some ax)
    {Γ : Ctx (mm0Sig T)} {assign : BoundAssign T ax Γ}
    {hHead : MM0Head T}
    (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world T)).arity)
    (hprems : ∀ p ∈ (liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ))
    (hid : id < 109 := by decide) :
    ∃ (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T))
      (_ : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
      (σ' : OSLF.Binding.ContextualFamily.Assignment
              (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
      (tC : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort),
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (axOf id).conclusion claimSort tC ∧
      (∀ i : Fin (axOf id).hypotheses.length,
        ∃ tH : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ claimSort,
          ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (axOf id).hypotheses[i] claimSort tH ∧
          semClaimTerm E eqs (instF σ' tH)) ∧
      (semClaimTerm E eqs (instF σ' tC) →
        semJudgment E eqs ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)) := by
  obtain ⟨regEntries, hre, σ', tC, hreadC, hps, hgoal⟩ := unpackAx ok σ hprems
  have heq : ax = axOf id := ax_eq_axOf hid hax
  have hconcl : ax.conclusion = (axOf id).conclusion := congrArg TheoremDecl.conclusion heq
  have hhyps : ax.hypotheses = (axOf id).hypotheses := congrArg TheoremDecl.hypotheses heq
  rw [hconcl] at hreadC
  exact ⟨regEntries, hre, σ', tC, hreadC,
    fin_forall_cast (P := fun h => ∃ tH,
      ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h claimSort tH ∧
      semClaimTerm E eqs (instF σ' tH)) hhyps hps, hgoal⟩

end UnpackAndAxioms

/-! ### Bound-variable, dependency-link, and `EvalExpr`/`ReadsScope` inversion helpers -/

theorem ax_arg_eq {id : Nat} {ax : TheoremDecl} (hax : T.theoremSignature id = some ax)
    (j : Nat) (hid : id < 109 := by decide) :
    ax.arguments[j]? = (axOf id).arguments[j]? :=
  congrArg (fun d => d.arguments[j]?) (ax_eq_axOf hid hax)

theorem ax_bound_mem {id : Nat} {ax : TheoremDecl} (hax : T.theoremSignature id = some ax)
    {u : Nat} (hid : id < 109 := by decide) (hu : u ∈ boundPositions (axOf id).arguments := by decide) :
    u ∈ boundPositions ax.arguments := by
  rw [ax_eq_axOf hid hax]; exact hu

theorem bound_lookup_expr {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    (assign : BoundAssign T ax Γ) {u : Nat}
    (hu : u ∈ boundPositions ax.arguments) (harg : ax.arguments[u]? = some (.bound exprSortIdx)) :
    ∃ x : Var Γ exprSort, assign.bMap.lookup u = some ⟨exprSort, x⟩ := by
  obtain ⟨s, x, hlk, hsort⟩ := assign.covers u hu
  rw [harg] at hsort
  have hs : s = exprSort := Subtype.ext (Option.some.inj hsort).symm
  subst hs; exact ⟨x, hlk⟩

theorem bound_lt_len {ax : TheoremDecl} {u : Nat} (hu : u ∈ boundPositions ax.arguments) :
    u < ax.arguments.length := by
  unfold boundPositions at hu
  exact List.mem_range.mp (List.mem_filter.mp hu).1

theorem bvar_depth0_inst {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {u : Nat} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ exprSort}
    (hu : u ∈ boundPositions ax.arguments) (harg : ax.arguments[u]? = some (.bound exprSortIdx))
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var u) exprSort t) :
    ∃ x : Var Γ exprSort, assign.bMap.lookup u = some ⟨exprSort, x⟩ ∧ instF σ' t = .var x := by
  obtain ⟨x, hlk⟩ := bound_lookup_expr assign hu harg
  have henv : axEnv0 ax assign.bMap u = some ⟨exprSort, x⟩ := by
    simp only [axEnv0, bound_lt_len hu, ↓reduceIte]; exact hlk
  obtain ⟨_, heq⟩ := inst_reads_bvar hr henv σ'
  exact ⟨x, hlk, heq⟩

theorem bvar_depth1_zero {F : Frame (mm0Sig T)} {rm : RegMap T F}
    {Γ : Ctx (mm0Sig T)} {env_v : VarEnv (mm0Sig T) Γ}
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity)
    {u : Nat} {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) (exprSort :: Γ) exprSort}
    (hr : ReadsTerm rm (VarEnv.cons u exprSort env_v) (.var u) exprSort t) :
    instF σ' t = .var .zero := by
  have henv : VarEnv.cons u exprSort env_v u = some ⟨exprSort, .zero⟩ := by simp [VarEnv.cons]
  obtain ⟨_, heq⟩ := inst_reads_bvar hr henv σ'
  exact heq

omit B_ext in
private theorem reg_entry_of_arg {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    {j s : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular s deps)) :
    ∃ k : Fin regEntries.length,
      (regEntries.get k).1 = j ∧
      axEnv0 ax assign.bMap j = none ∧
      axRegMap ax assign.bMap regEntries j = some ⟨k, (regEntries.get k).2.1.map fun (v, pos) =>
        match assign.bMap.find? (fun p => @sameVar (mm0Sig T) Γ _ _ p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos⟩ := by
  have hjLt : j < ax.arguments.length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at harg
  have hjNotBd : Kernel.Context.isBound ax.arguments j = false := by
    simp [Kernel.Context.isBound, harg]
  have hjReg : j ∈ regularPositions ax.arguments := by
    unfold regularPositions
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hjLt, by simp [hjNotBd]⟩
  have hjFst : j ∈ regEntries.map Prod.fst := by
    rw [(regEntries_mem_spec hre).1]; exact hjReg
  have hnone : axEnv0 ax assign.bMap j = none := by
    simp only [axEnv0, hjLt, ↓reduceIte]
    cases hlk : assign.bMap.lookup j with
    | none => exact hlk
    | some _ =>
        have hbd := assign.onlyBound j (by simp [hlk])
        unfold boundPositions at hbd
        have := (List.mem_filter.mp hbd).2
        rw [hjNotBd] at this; cases this
  cases hfind : regEntries.findFinIdx? (fun e => e.1 == j) with
  | none =>
      obtain ⟨e, he, hej⟩ := List.mem_map.mp hjFst
      have hfalse := List.findFinIdx?_eq_none_iff.mp hfind e he
      exact False.elim (hfalse (beq_iff_eq.mpr hej))
  | some k =>
      have hk1 : (regEntries.get k).1 = j := by
        have hpred := List.findFinIdx?_eq_some_iff.mp hfind
        exact beq_iff_eq.mp hpred.1
      exact ⟨k, hk1, hnone, by simp only [axRegMap, hfind]; rfl⟩

theorem rvar_fresh_of_reads {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j s : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular s deps))
    {ms : MM0Sort T}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ ms}
    (hr : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) ms t)
    {u : Nat} (hu : u ∈ boundPositions ax.arguments) (hnot : u ∉ deps)
    {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩) :
    ¬ FreeIn (S := FSig T) x (instF σ' t) := by
  obtain ⟨k, hk1, hnone, hreg⟩ := reg_entry_of_arg hre harg
  obtain ⟨hs, r₀, heq, hr₀⟩ := inst_reads_rvar hr hnone hreg σ'
  cases hs
  rw [show instF σ' t = rename (S := FSig T) r₀ (σ' k) from heq]
  exact rvar_depth0_fresh hre (hk1.symm ▸ harg) hr₀ hu hnot hx (σ' k)

private theorem heq_of_eq_cast {α : Sort _} {P : α → Sort _} {a b : α} (h : a = b)
    {x : P b} {y : P a} (hx : x = h ▸ y) : HEq x y := by
  subst h; cases hx; exact HEq.rfl

private theorem cast_ctxVars_get {S : Signature} {Γ : Ctx S}
    {L₁ L₂ : List ((Σ s : S.Srt, Var Γ s) × Nat)} (h : L₁ = L₂)
    {p : Nat} {s' : S.Srt} {v : Var (L₁.map fun q => q.1.1) s'}
    (hp : (ctxVars (L₁.map fun q => q.1.1))[p]? = some ⟨s', v⟩) :
    (ctxVars (L₂.map fun q => q.1.1))[p]? = some ⟨s', h ▸ v⟩ := by
  subst h; exact hp

theorem rvar_depth1_link {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j : Nat} {ms : MM0Sort T} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular ms.val deps))
    {u : Nat} {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    {t₀ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ ms}
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) (exprSort :: Γ) ms}
    (hr₀ : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) (.var j) ms t₀)
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) (VarEnv.cons u exprSort (axEnv0 ax assign.bMap)) (.var j) ms t₁) :
    ¬ FreeIn (S := FSig T) (.succ x) (instF σ' t₁) ∧
    rename (S := FSig T) (openAt x) (instF σ' t₁) = instF σ' t₀ ∧
    (u ∉ deps → u ∈ boundPositions ax.arguments → instF σ' t₁ = weaken (t := exprSort) (instF σ' t₀)) ∧
    (∀ u' y, u' ≠ u → u' ∈ boundPositions ax.arguments → u' ∉ deps →
      assign.bMap.lookup u' = some ⟨exprSort, y⟩ → ¬ FreeIn (S := FSig T) (.succ y) (instF σ' t₁)) := by
  obtain ⟨k, hk1, hnone0, hreg⟩ := reg_entry_of_arg hre harg
  have hju : j ≠ u := by
    intro heq; subst heq
    have hbd := assign.onlyBound j (by simp [hx])
    unfold boundPositions at hbd
    have h2 := (List.mem_filter.mp hbd).2
    simp [Kernel.Context.isBound, harg] at h2
  have hnone1 : VarEnv.cons u exprSort (axEnv0 ax assign.bMap) j = none := by
    simp [VarEnv.cons, hju, hnone0]
  obtain ⟨hs₀, r₀, heq₀, hr₀'⟩ := inst_reads_rvar hr₀ hnone0 hreg σ'
  obtain ⟨hs₁, r₁, heq₁, hr₁'⟩ := inst_reads_rvar hr₁ hnone1 hreg σ'
  have hprops := rvar_depth1_props hre (hk1.symm ▸ harg) hx hr₀' hr₁' (σ' k)
  have hmain : ∀ {s : MM0Sort T}
      {a : FTerm Γ s} {b : FTerm (exprSort :: Γ) s}
      {t0 : FTerm Γ ms} {t1 : FTerm (exprSort :: Γ) ms},
      s = ms → HEq t0 a → HEq t1 b →
      (¬ FreeIn (S := FSig T) (.succ x) b ∧
       rename (S := FSig T) (openAt x) b = a ∧
       (u ∉ deps → u ∈ boundPositions ax.arguments → b = weaken (t := exprSort) a) ∧
       (∀ u' y, u' ≠ u → u' ∈ boundPositions ax.arguments → u' ∉ deps →
         assign.bMap.lookup u' = some ⟨exprSort, y⟩ → ¬ FreeIn (S := FSig T) (.succ y) b)) →
      ¬ FreeIn (S := FSig T) (.succ x) t1 ∧
      rename (S := FSig T) (openAt x) t1 = t0 ∧
      (u ∉ deps → u ∈ boundPositions ax.arguments → t1 = weaken (t := exprSort) t0) ∧
      (∀ u' y, u' ≠ u → u' ∈ boundPositions ax.arguments → u' ∉ deps →
        assign.bMap.lookup u' = some ⟨exprSort, y⟩ → ¬ FreeIn (S := FSig T) (.succ y) t1) := by
    intro s _ _ _ _ hs h0 h1 hp; subst hs; cases eq_of_heq h0; cases eq_of_heq h1; exact hp
  exact hmain hs₀ (heq_of_eq_cast hs₀ heq₀) (heq_of_eq_cast hs₁ heq₁) hprops

/-- A regular variable at depth 1 whose `deps` exclude the bound variable `u` cannot mention
the newly bound `Var.zero` (used directly by `fstepFree` to discharge `hasLooseBVar 0 = false`). -/
theorem rvar_depth1_avoid_zero {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j : Nat} {ms : MM0Sort T} {deps : Finset Nat}
    (harg : ax.arguments[j]? = some (.regular ms.val deps))
    {u : Nat} (hu : u ∈ boundPositions ax.arguments) (hnot : u ∉ deps)
    {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) (exprSort :: Γ) ms}
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) (VarEnv.cons u exprSort (axEnv0 ax assign.bMap)) (.var j) ms t₁) :
    ¬ FreeIn (S := FSig T) (Var.zero : Var (exprSort :: Γ) exprSort) (instF σ' t₁) := by
  obtain ⟨k, hk1, hnone0, hreg⟩ := reg_entry_of_arg hre harg
  have hju : j ≠ u := by
    intro heq; subst heq
    have hbd := assign.onlyBound j (by simp [hx])
    unfold boundPositions at hbd
    have h2 := (List.mem_filter.mp hbd).2; simp [Kernel.Context.isBound, harg] at h2
  have hnone1 : VarEnv.cons u exprSort (axEnv0 ax assign.bMap) j = none := by
    simp [VarEnv.cons, hju, hnone0]
  obtain ⟨hs₁, r₁, heq₁, hr₁'⟩ := inst_reads_rvar hr₁ hnone1 hreg σ'
  have hno : ¬ FreeIn (S := FSig T) (Var.zero : Var (exprSort :: Γ) exprSort) (rename (S := FSig T) r₁ (σ' k)) := by
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨s0, deps0, harg0, _, hallowEq⟩ := hspec k
    have hsd := Option.some.inj (harg0.symm.trans (hk1.symm ▸ harg)); cases hsd
    refine not_freeIn_rename_of_avoid (S := FSig T) r₁ Var.zero (σ' k) fun s' v => ?_
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    have hcv := cast_ctxVars_get (S := mm0Sig T) hallowEq hp
    obtain ⟨w, pos, hgetA, _, hforb⟩ := allowedVarsIdx_getElem _ hcv
    have hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos) := by rw [hallowEq]; exact hgetA
    obtain ⟨d, hd, henv0, hdu, _⟩ := axEnv0_depIdx_eq hre hget
    obtain ⟨d1, hd1, h1⟩ := hr₁' p s' v hp
    have hdEq : d = d1 := Option.some.inj (hd.symm.trans hd1); subst hdEq
    have hneU : d ≠ u := by
      intro hEq; subst hEq
      have hltU : d < ax.arguments.length := bound_lt_len hu
      simp only [axEnv0, hltU, ↓reduceIte] at henv0
      have hwx := Option.some.inj (henv0.symm.trans hx)
      rcases Sigma.mk.inj_iff.mp hwx with ⟨rfl, hweq⟩
      cases eq_of_heq hweq
      have hff := hforb ⟨exprSort, x⟩ (List.mem_filterMap.mpr ⟨d, hu, by simp only [hnot, ↓reduceIte]; exact hx⟩)
      rw [sameVar_self] at hff; cases hff
    simp only [VarEnv.cons, hneU, ↓reduceIte, henv0, Option.map_some, Option.some.injEq] at h1
    have h1eq : Var.succ w = r₁ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    rw [← h1eq]; rfl
  have hcast : ∀ {s : MM0Sort T}
      {b : FTerm (exprSort :: Γ) s} {t1 : FTerm (exprSort :: Γ) ms},
      s = ms → HEq t1 b → ¬ FreeIn (S := FSig T) Var.zero b → ¬ FreeIn (S := FSig T) Var.zero t1 := by
    intro s _ _ hs h1 hb; subst hs; cases eq_of_heq h1; exact hb
  exact hcast hs₁ (heq_of_eq_cast hs₁ heq₁) hno

theorem rvar_depth1_fresh_other {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular exprSortIdx deps))
    {u u' : Nat} (hne : u' ≠ u) (hu' : u' ∈ boundPositions ax.arguments) (hnot' : u' ∉ deps)
    {x y : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    (hy : assign.bMap.lookup u' = some ⟨exprSort, y⟩)
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) (exprSort :: Γ) exprSort}
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) (VarEnv.cons u exprSort (axEnv0 ax assign.bMap)) (.var j) exprSort t₁) :
    ¬ FreeIn (S := FSig T) (.succ y) (instF σ' t₁) := by
  obtain ⟨k, hk1, hnone0, hreg⟩ := reg_entry_of_arg hre harg
  have hju : j ≠ u := by
    intro heq; subst heq
    have hbd := assign.onlyBound j (by simp [hx])
    unfold boundPositions at hbd
    have h2 := (List.mem_filter.mp hbd).2; simp [Kernel.Context.isBound, harg] at h2
  have hnone1 : VarEnv.cons u exprSort (axEnv0 ax assign.bMap) j = none := by
    simp [VarEnv.cons, hju, hnone0]
  obtain ⟨hs₁, r₁, heq₁, hr₁'⟩ := inst_reads_rvar hr₁ hnone1 hreg σ'
  have hno : ¬ FreeIn (S := FSig T) (.succ y) (rename (S := FSig T) r₁ (σ' k)) := by
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨s0, deps0, harg0, _, hallowEq⟩ := hspec k
    have hsd := Option.some.inj (harg0.symm.trans (hk1.symm ▸ harg)); cases hsd
    refine not_freeIn_rename_of_avoid (S := FSig T) r₁ (.succ y) (σ' k) fun s' v => ?_
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    have hcv := cast_ctxVars_get (S := mm0Sig T) hallowEq hp
    obtain ⟨w, pos, hgetA, _, hforb⟩ := allowedVarsIdx_getElem _ hcv
    have hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos) := by rw [hallowEq]; exact hgetA
    obtain ⟨d, hd, henv0, _, _⟩ := axEnv0_depIdx_eq hre hget
    obtain ⟨d1, hd1, h1⟩ := hr₁' p s' v hp
    have hdEq : d = d1 := Option.some.inj (hd.symm.trans hd1); subst hdEq
    by_cases hdu : d = u
    · subst hdu
      simp only [VarEnv.cons, ↓reduceIte, Option.some.injEq] at h1
      rcases Sigma.mk.inj_iff.mp h1 with ⟨hs', h1v⟩
      subst hs'; rw [eq_of_heq h1v.symm]; rfl
    · simp only [VarEnv.cons, hdu, ↓reduceIte, henv0, Option.map_some, Option.some.injEq] at h1
      have h1eq : Var.succ w = r₁ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      rw [← h1eq]
      exact (sameVar_fsig_eq y w).trans
        (hforb ⟨exprSort, y⟩ (List.mem_filterMap.mpr ⟨u', hu', by simp only [hnot', ↓reduceIte]; exact hy⟩))
  have hcast : ∀ {s : MM0Sort T}
      {b : FTerm (exprSort :: Γ) s} {t1 : FTerm (exprSort :: Γ) exprSort},
      s = exprSort → HEq t1 b → ¬ FreeIn (S := FSig T) (.succ y) b → ¬ FreeIn (S := FSig T) (.succ y) t1 := by
    intro s _ _ hs h1 hb; subst hs; cases eq_of_heq h1; exact hb
  exact hcast hs₁ (heq_of_eq_cast hs₁ heq₁) hno

theorem rvar_depth2_link {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    (σ' : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world (axFrame regEntries)).arity (emptyFrame (S_world T)).arity)
    {j : Nat} {deps : Finset Nat} (harg : ax.arguments[j]? = some (.regular exprSortIdx deps))
    {u₁ u₂ : Nat} (hneU : u₁ ≠ u₂)
    {x y : Var Γ exprSort} (hx : assign.bMap.lookup u₁ = some ⟨exprSort, x⟩)
    (hy : assign.bMap.lookup u₂ = some ⟨exprSort, y⟩)
    {t₁ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) (exprSort :: Γ) exprSort}
    {t₂ : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) (exprSort :: exprSort :: Γ) exprSort}
    (hr₁ : ReadsTerm (axRegMap ax assign.bMap regEntries) (VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap)) (.var j) exprSort t₁)
    (hr₂ : ReadsTerm (axRegMap ax assign.bMap regEntries) (VarEnv.cons u₂ exprSort (VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap))) (.var j) exprSort t₂) :
    ¬ FreeIn (S := FSig T) (.succ (.succ y)) (instF σ' t₂) ∧
    rename (S := FSig T) (openAtInner y) (instF σ' t₂) = instF σ' t₁ := by
  obtain ⟨k, _, hnone0, hreg⟩ := reg_entry_of_arg hre harg
  have hju₁ : j ≠ u₁ := by
    intro heq; subst heq; have hbd := assign.onlyBound j (by simp [hx])
    unfold boundPositions at hbd; have h2 := (List.mem_filter.mp hbd).2; simp [Kernel.Context.isBound, harg] at h2
  have hju₂ : j ≠ u₂ := by
    intro heq; subst heq; have hbd := assign.onlyBound j (by simp [hy])
    unfold boundPositions at hbd; have h2 := (List.mem_filter.mp hbd).2; simp [Kernel.Context.isBound, harg] at h2
  have hnone1 : VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap) j = none := by
    simp [VarEnv.cons, hju₁, hnone0]
  have hnone2 : VarEnv.cons u₂ exprSort (VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap)) j = none := by
    simp [VarEnv.cons, hju₂, hju₁, hnone0]
  obtain ⟨hs₁, r₁, heq₁, hr₁'⟩ := inst_reads_rvar hr₁ hnone1 hreg σ'
  obtain ⟨hs₂, r₂, heq₂, hr₂'⟩ := inst_reads_rvar hr₂ hnone2 hreg σ'
  have hprops := rvar_depth2_props hre hneU hy hr₁' hr₂' (σ' k)
  have hmain : ∀ {s : MM0Sort T}
      {a : FTerm (exprSort :: Γ) s} {b : FTerm (exprSort :: exprSort :: Γ) s}
      {t1 : FTerm (exprSort :: Γ) exprSort} {t2 : FTerm (exprSort :: exprSort :: Γ) exprSort},
      s = exprSort → HEq t1 a → HEq t2 b →
      (¬ FreeIn (S := FSig T) (.succ (.succ y)) b ∧ rename (S := FSig T) (openAtInner y) b = a) →
      ¬ FreeIn (S := FSig T) (.succ (.succ y)) t2 ∧ rename (S := FSig T) (openAtInner y) t2 = t1 := by
    intro s _ _ _ _ hs h1 h2 hp; subst hs; cases eq_of_heq h1; cases eq_of_heq h2; exact hp
  exact hmain hs₁ (heq_of_eq_cast hs₁ heq₁) (heq_of_eq_cast hs₂ heq₂) hprops

section EvalInv
variable [X_ext : ProjExtExpr T]

theorem evalExpr_inv_var {Γ : Ctx (FSig T)} {ρ : GScope Γ} {x : Var Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ (.var x) e) : ∃ i, ρ x = some i ∧ e = .bvar i := by
  generalize ht : (Mettapedia.OSLF.Binding.Term.var (S := FSig T) x) = t at h
  cases h with
  | var hv => cases ht; exact ⟨_, hv, rfl⟩
  | univ | constant _ | app _ _ | lam _ _ | pi _ _ | proj _ _ | extra _ => cases ht

theorem evalExpr_inv_univ {Γ : Ctx (FSig T)} {ρ : GScope Γ} {l : FTerm Γ levelSort} {e : Spec.Expr}
    (h : EvalExpr ρ (mkFUniv l) e) : e = .sort (denLevel l) := by
  generalize ht : mkFUniv l = t at h
  cases h with
  | univ => cases ht; rfl
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opUniv, mkMM0Op] at hge; omega
  | var _ | constant _ | app _ _ | lam _ _ | pi _ _ | proj _ _ => cases ht

theorem evalExpr_inv_const {Γ : Ctx (FSig T)} {ρ : GScope Γ} {c : FTerm Γ nameSort}
    {ls : FTerm Γ levelsSort} {e : Spec.Expr} (h : EvalExpr ρ (mkFConst c ls) e) :
    ∃ nm, denName c = SemName.embed nm ∧ e = .const nm (denLevels ls) := by
  generalize ht : mkFConst c ls = t at h
  cases h with
  | constant hnm => cases ht; exact ⟨_, hnm, rfl⟩
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opConst, mkMM0Op] at hge; omega
  | var _ | univ | app _ _ | lam _ _ | pi _ _ | proj _ _ => cases ht

theorem evalExpr_inv_app {Γ : Ctx (FSig T)} {ρ : GScope Γ} {f a : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ (mkFApp f a) e) :
    ∃ ef ea, EvalExpr ρ f ef ∧ EvalExpr ρ a ea ∧ e = .app ef ea := by
  generalize ht : mkFApp f a = t at h
  cases h with
  | app hf ha => cases ht; exact ⟨_, _, hf, ha, rfl⟩
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opApp, mkMM0Op] at hge; omega
  | var _ | univ | constant _ | lam _ _ | pi _ _ | proj _ _ => cases ht

theorem evalExpr_inv_lam {Γ : Ctx (FSig T)} {ρ : GScope Γ} {A : FTerm Γ exprSort}
    {b : FTerm (exprSort :: Γ) exprSort} {e : Spec.Expr} (h : EvalExpr ρ (mkFLam A b) e) :
    ∃ eA eb, EvalExpr ρ A eA ∧ EvalExpr (pushGScope ρ) b eb ∧ e = .lam eA eb := by
  generalize ht : mkFLam A b = t at h
  cases h with
  | lam hA hb => cases ht; exact ⟨_, _, hA, hb, rfl⟩
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opLam, mkMM0Op] at hge; omega
  | var _ | univ | constant _ | app _ _ | pi _ _ | proj _ _ => cases ht

theorem evalExpr_inv_pi {Γ : Ctx (FSig T)} {ρ : GScope Γ} {A : FTerm Γ exprSort}
    {b : FTerm (exprSort :: Γ) exprSort} {e : Spec.Expr} (h : EvalExpr ρ (mkFPi A b) e) :
    ∃ eA eb, EvalExpr ρ A eA ∧ EvalExpr (pushGScope ρ) b eb ∧ e = .forallE eA eb := by
  generalize ht : mkFPi A b = t at h
  cases h with
  | pi hA hb => cases ht; exact ⟨_, _, hA, hb, rfl⟩
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opPi, mkMM0Op] at hge; omega
  | var _ | univ | constant _ | app _ _ | lam _ _ | proj _ _ => cases ht

theorem evalExpr_inv_proj {Γ : Ctx (FSig T)} {ρ : GScope Γ} {tn : FTerm Γ nameSort}
    {i : FTerm Γ numSort} {s : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ (mkFProj tn i s) e) :
    ∃ nm es, denName tn = SemName.embed nm ∧ EvalExpr ρ s es ∧ e = .proj nm (denNum i) es := by
  generalize ht : mkFProj tn i s = t at h
  cases h with
  | proj hnm hs => cases ht; exact ⟨_, _, hnm, hs, rfl⟩
  | extra hex =>
      rcases Mettapedia.OSLF.Binding.Term.op.inj ht with ⟨hop, _⟩
      cases hop; have hge := ProjExtExpr.extra_id_ge hex; simp only [opProj, mkMM0Op] at hge; omega
  | var _ | univ | constant _ | app _ _ | lam _ _ | pi _ _ => cases ht

theorem evalExprs_inv_nil {Γ : Ctx (FSig T)} {ρ : GScope Γ} {es : List Spec.Expr}
    (h : EvalExprs ρ mkFEnil es) : es = [] := by
  generalize ht : (mkFEnil : FTerm Γ exprsSort) = t at h
  cases h with
  | nil => rfl
  | cons _ _ => cases ht

theorem evalExprs_inv_cons {Γ : Ctx (FSig T)} {ρ : GScope Γ} {a : FTerm Γ exprSort}
    {as : FTerm Γ exprsSort} {es : List Spec.Expr}
    (h : EvalExprs ρ (mkFEcons a as) es) :
    ∃ ea eas, EvalExpr ρ a ea ∧ EvalExprs ρ as eas ∧ es = ea :: eas := by
  generalize ht : mkFEcons a as = t at h
  cases h with
  | nil => cases ht
  | cons ha has => cases ht; exact ⟨_, _, ha, has, rfl⟩

theorem readsScope_inv_push {Γ : Ctx (FSig T)} {G : FTerm Γ scopeSort} {x : Var Γ exprSort}
    {A : FTerm Γ exprSort} {ΓL : List Spec.LocalDecl} {ρ : GScope Γ}
    (h : ReadsScope (mkFPush G (.var x) A) ΓL ρ) :
    ∃ ΓL' ρ' eA, ΓL = .cdecl eA :: ΓL' ∧ ρ = pushVar x ρ' ∧
      ReadsScope G ΓL' ρ' ∧ ρ' x = none ∧ EvalExpr ρ' A eA := by
  generalize hs : mkFPush G (.var x) A = s at h
  cases h with
  | empty => cases hs
  | push hG hnone hA => cases hs; exact ⟨_, _, _, rfl, rfl, hG, hnone, hA⟩

end EvalInv

theorem subst_binder_step {Γ : Ctx (FSig T)} {y : Var Γ exprSort}
    {a : FTerm Γ exprSort} {b₂ : FTerm (exprSort :: exprSort :: Γ) exprSort}
    {b'₁ : FTerm (exprSort :: Γ) exprSort}
    (hnoA : ¬ FreeIn (S := FSig T) y a)
    (hnoB2 : ¬ FreeIn (S := FSig T) (.succ (.succ y)) b₂)
    (hnoB'1 : ¬ FreeIn (S := FSig T) (.succ y) b'₁)
    (hprem : rename (S := FSig T) (openAt y) b'₁ = subst0 a (rename (S := FSig T) (openAtInner y) b₂)) :
    OSLF.Binding.bind (S := FSig T) (liftSub (sub0 a) [exprSort]) b₂ = b'₁ := by
  have hnoL : ¬ FreeIn (S := FSig T) (.succ y)
      (OSLF.Binding.bind (S := FSig T) (liftSub (sub0 a) [exprSort]) b₂) := by
    intro hf
    obtain ⟨s', v, hv, hfv⟩ := (freeIn_bind_imp (S := FSig T) (liftSub (sub0 a) [exprSort]) (.succ y) b₂) hf
    cases v with
    | zero => change sameVar (.succ y) .zero = true at hfv; cases hfv
    | succ v1 =>
        cases v1 with
        | zero =>
            change FreeIn (S := FSig T) (.succ y) (weaken (t := exprSort) a) at hfv
            obtain ⟨s'', w, hw, hsame⟩ := (freeIn_rename_iff (S := FSig T) (fun _ v => .succ v) (.succ y) a).mp hfv
            obtain ⟨rfl, heqw⟩ := sameVar_eq hsame; cases heqw; exact hnoA hw
        | succ w =>
            change sameVar (.succ y) (.succ w) = true at hfv
            obtain ⟨rfl, heqw⟩ := sameVar_eq hfv; cases heqw; exact hnoB2 hv
  have hopen : rename (S := FSig T) (openAt y)
      (OSLF.Binding.bind (S := FSig T) (liftSub (sub0 a) [exprSort]) b₂) =
      subst0 a (rename (S := FSig T) (openAtInner y) b₂) := by
    unfold subst0
    rw [rename_bind (S := FSig T), bind_rename (S := FSig T)]
    congr 1; funext s' v
    cases v with
    | zero => rfl
    | succ v1 =>
        cases v1 with
        | zero =>
            change rename (S := FSig T) (openAt y) (weaken (t := exprSort) a) = a
            unfold weaken; rw [rename_comp (S := FSig T)]
            exact rename_id (S := FSig T) a
        | succ w => rfl
  exact rename_openAt_inj hnoL hnoB'1 (hopen.trans hprem.symm)

/-! ## Section 2: Group 1 — Universe and Level Arithmetic (`0..35`, 36 axioms) -/

section CoreAxiomProofs
variable [X_ext : ProjExtExpr T] [C_ext : ProjExtClaims T]

theorem ax_00_bitOff (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 0 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, _, hdm⟩ := reads_off σ' hm
  have hdi := reads_zero σ' hi; have hda := reads_base σ' ha
  exact hgoal (hC.mpr ⟨false, by simp [hdm, hdi], by simp [hda]⟩)

theorem ax_01_bitOn (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 1 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, _, hdm⟩ := reads_on σ' hm; have hdi := reads_zero σ' hi
  obtain ⟨_, ha1, hda⟩ := reads_succ σ' ha
  obtain ⟨_, ha2, hda1⟩ := reads_param σ' ha1; have hda2 := reads_zero σ' ha2
  exact hgoal (hC.mpr ⟨true, by simp [hdm, hdi], by simp [hda, hda1, hda2, hdi]⟩)

theorem ax_02_offZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 2 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, hm0, hdm⟩ := reads_off σ' hm; obtain ⟨_, hi0, hdi⟩ := reads_next σ' hi
  have hda := reads_base σ' ha
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hm1, hi1, ha1, hP1⟩ := reads_atBit σ' E eqs hr1
  obtain ⟨b, hb1, hlv1⟩ := hP1.mp hs1; have hda1 := reads_base σ' ha1
  obtain rfl := readsTerm_eq hm0 hm1; obtain rfl := readsTerm_eq hi0 hi1
  cases b
  · exact hgoal (hC.mpr ⟨false, by simp [hdm, hdi, hb1], by simp [hda]⟩)
  · simp [hda1] at hlv1

theorem ax_03_onZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 3 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, hm0, hdm⟩ := reads_on σ' hm; obtain ⟨_, hi0, hdi⟩ := reads_next σ' hi
  have hda := reads_base σ' ha
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hm1, hi1, ha1, hP1⟩ := reads_atBit σ' E eqs hr1
  obtain ⟨b, hb1, hlv1⟩ := hP1.mp hs1; have hda1 := reads_base σ' ha1
  obtain rfl := readsTerm_eq hm0 hm1; obtain rfl := readsTerm_eq hi0 hi1
  cases b
  · exact hgoal (hC.mpr ⟨false, by simp [hdm, hdi, hb1], by simp [hda]⟩)
  · simp [hda1] at hlv1

theorem ax_04_offSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 4 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, hm0, hdm⟩ := reads_off σ' hm; obtain ⟨_, hi0, hdi⟩ := reads_next σ' hi
  obtain ⟨_, ha1, hda⟩ := reads_succ σ' ha; obtain ⟨_, ha2, hda1⟩ := reads_param σ' ha1
  obtain ⟨_, ha3, hda2⟩ := reads_next σ' ha2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hm1, hi1, hb1, hP1⟩ := reads_atBit σ' E eqs hr1
  obtain ⟨b, hbit, hlv⟩ := hP1.mp hs1; obtain ⟨_, _, hdb1⟩ := reads_succ σ' hb1
  obtain rfl := readsTerm_eq hm0 hm1; obtain rfl := readsTerm_eq hi0 hi1; obtain rfl := readsTerm_eq hi0 ha3
  cases b
  · simp [hdb1] at hlv
  · exact hgoal (hC.mpr ⟨true, by simp [hdm, hdi, hbit], by simp [hda, hda1, hda2, hdi]⟩)

theorem ax_05_onSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 5 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hi, ha, hC⟩ := reads_atBit σ' E eqs hreadC
  obtain ⟨_, hm0, hdm⟩ := reads_on σ' hm; obtain ⟨_, hi0, hdi⟩ := reads_next σ' hi
  obtain ⟨_, ha1, hda⟩ := reads_succ σ' ha; obtain ⟨_, ha2, hda1⟩ := reads_param σ' ha1
  obtain ⟨_, ha3, hda2⟩ := reads_next σ' ha2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hm1, hi1, hb1, hP1⟩ := reads_atBit σ' E eqs hr1
  obtain ⟨b, hbit, hlv⟩ := hP1.mp hs1; obtain ⟨_, _, hdb1⟩ := reads_succ σ' hb1
  obtain rfl := readsTerm_eq hm0 hm1; obtain rfl := readsTerm_eq hi0 hi1; obtain rfl := readsTerm_eq hi0 ha3
  cases b
  · simp [hdb1] at hlv
  · exact hgoal (hC.mpr ⟨true, by simp [hdm, hdi, hbit], by simp [hda, hda1, hda2, hdi]⟩)

theorem ax_06_vanBase (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 6 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, ha, hC⟩ := reads_vanishes σ' E eqs hreadC
  have hda := reads_base σ' ha
  exact hgoal (hC.mpr fun _ => by simp [hda, VLevel.eval])

theorem ax_07_vanJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 7 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hab, hC⟩ := reads_vanishes σ' E eqs hreadC
  obtain ⟨_, _, ha, hb, hdj⟩ := reads_join σ' hab
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, ha1, hP1⟩ := reads_vanishes σ' E eqs hr1
  obtain ⟨_, hb2, hP2⟩ := reads_vanishes σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval, hP1.mp hs1 ns, hP2.mp hs2 ns])

theorem ax_08_posSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 8 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, ha, hC⟩ := reads_positive σ' E eqs hreadC
  obtain ⟨_, _, hds⟩ := reads_succ σ' ha
  exact hgoal (hC.mpr fun _ => by simp [hds, VLevel.eval])

theorem ax_09_posLeft (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 9 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hab, hC⟩ := reads_positive σ' E eqs hreadC
  obtain ⟨_, _, ha, _, hdj⟩ := reads_join σ' hab
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, ha1, hP1⟩ := reads_positive σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval]; exact Or.inl (hP1.mp hs1 ns))

theorem ax_10_posRight (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 10 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, hab, hC⟩ := reads_positive σ' E eqs hreadC
  obtain ⟨_, _, _, hb, hdj⟩ := reads_join σ' hab
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, hb1, hP1⟩ := reads_positive σ' E eqs hr1
  obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval]; exact Or.inr (hP1.mp hs1 ns))

theorem ax_11_succDirect (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 11 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_successor σ' E eqs hreadC
  obtain ⟨_, ha1, hds⟩ := reads_succ σ' hb
  obtain rfl := readsTerm_eq ha ha1
  exact hgoal (hC.mpr fun _ => by simp [hds, VLevel.eval])

theorem ax_12_succJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 12 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hab, hxy, hC⟩ := reads_successor σ' E eqs hreadC
  obtain ⟨_, _, ha, hb, hdj1⟩ := reads_join σ' hab; obtain ⟨_, _, hx, hy, hdj2⟩ := reads_join σ' hxy
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, ha1, hx1, hP1⟩ := reads_successor σ' E eqs hr1
  obtain ⟨_, _, hb2, hy2, hP2⟩ := reads_successor σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hx hx1; obtain rfl := readsTerm_eq hy hy2
  exact hgoal (hC.mpr fun ns => by simp only [hdj1, hdj2, VLevel.eval, hP1.mp hs1 ns, hP2.mp hs2 ns, Nat.max_def]; split <;> split <;> omega)

theorem ax_13_branchZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 13 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hx, hC⟩ := reads_branch σ' E eqs hreadC
  have hda := reads_base σ' ha; have hdx := reads_base σ' hx
  exact hgoal (hC.mpr ⟨by simp [hda, VLevel.WF], fun _ _ => by simp [hda, hdx, VLevel.eval]⟩)

theorem ax_14_branchParam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 14 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨tm, _, _, hm, hp, ha, hC⟩ := reads_branch σ' E eqs hreadC
  obtain ⟨ti, hi, hdp⟩ := reads_param σ' hp
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hm1, hi1, ha1, hP1⟩ := reads_atBit σ' E eqs hr1
  obtain ⟨b, hbit, hlv⟩ := hP1.mp hs1
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq hi hi1; obtain rfl := readsTerm_eq ha ha1
  have hlt : denNum (instF σ' ti) < (denMask (instF σ' tm)).length := by
    by_contra hge
    simp [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hbit
  refine hgoal (hC.mpr ⟨by simp [hdp, VLevel.WF, hlt], fun ns hag => ?_⟩)
  have hfit := hag (denNum (instF σ' ti)) b hbit
  have hres := Universe.residual ns (denNum (instF σ' ti))
  simp at hres
  cases b <;> simp [hdp, hlv, VLevel.eval] at hfit ⊢ <;> omega

theorem ax_15_branchSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 15 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hsa, hy, hC⟩ := reads_branch σ' E eqs hreadC
  obtain ⟨_, ha, hds⟩ := reads_succ σ' hsa
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hm1, ha1, hx1, hP1⟩ := reads_branch σ' E eqs hr1
  obtain ⟨_, _, hx2, hy2, hP2⟩ := reads_successor σ' E eqs hr2
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq ha ha1
  obtain rfl := readsTerm_eq hx1 hx2; obtain rfl := readsTerm_eq hy hy2
  obtain ⟨hwf, hev⟩ := hP1.mp hs1
  exact hgoal (hC.mpr ⟨by simp [hds, VLevel.WF, hwf], fun ns hag => by
    simp [hds, VLevel.eval, hP2.mp hs2, hev ns hag]⟩)

theorem ax_16_branchJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 16 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hab, hxy, hC⟩ := reads_branch σ' E eqs hreadC
  obtain ⟨_, _, ha, hb, hdj1⟩ := reads_join σ' hab; obtain ⟨_, _, hx, hy, hdj2⟩ := reads_join σ' hxy
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hm1, ha1, hx1, hP1⟩ := reads_branch σ' E eqs hr1
  obtain ⟨_, _, _, hm2, hb2, hy2, hP2⟩ := reads_branch σ' E eqs hr2
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq hm hm2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hx hx1; obtain rfl := readsTerm_eq hy hy2
  obtain ⟨hw1, he1⟩ := hP1.mp hs1; obtain ⟨hw2, he2⟩ := hP2.mp hs2
  exact hgoal (hC.mpr ⟨by simp [hdj1, VLevel.WF, hw1, hw2], fun ns hag => by
    simp [hdj1, hdj2, VLevel.eval, he1 ns hag, he2 ns hag]⟩)

theorem ax_17_branchImpZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 17 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hab, h0, hC⟩ := reads_branch σ' E eqs hreadC
  obtain ⟨_, tb, ha, hb, hdi⟩ := reads_imax σ' hab; have hd0 := reads_base σ' h0
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, hm1, ha1, _, hP1⟩ := reads_branch σ' E eqs hr1
  obtain ⟨_, _, _, hm2, hb2, hy2, hP2⟩ := reads_branch σ' E eqs hr2
  obtain ⟨_, hy3, hP3⟩ := reads_vanishes σ' E eqs hr3
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq hm hm2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2; obtain rfl := readsTerm_eq hy2 hy3
  obtain ⟨hw1, _⟩ := hP1.mp hs1; obtain ⟨hw2, he2⟩ := hP2.mp hs2; have hvan := hP3.mp hs3
  exact hgoal (hC.mpr ⟨by simp [hdi, VLevel.WF, hw1, hw2], fun ns hag => by
    have hbz : (denLevel (instF σ' tb)).eval ns = 0 := (he2 ns hag).symm.trans (hvan _)
    simp [hdi, hd0, VLevel.eval, Lean.Nat.imax, hbz]⟩)

theorem ax_18_branchImpPos (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 18 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hm, hab, hxy, hC⟩ := reads_branch σ' E eqs hreadC
  obtain ⟨_, tb, ha, hb, hdi⟩ := reads_imax σ' hab; obtain ⟨_, _, hx, hy, hdj⟩ := reads_join σ' hxy
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, hm1, ha1, hx1, hP1⟩ := reads_branch σ' E eqs hr1
  obtain ⟨_, _, _, hm2, hb2, hy2, hP2⟩ := reads_branch σ' E eqs hr2
  obtain ⟨_, hy3, hP3⟩ := reads_positive σ' E eqs hr3
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq hm hm2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hx hx1; obtain rfl := readsTerm_eq hy hy2; obtain rfl := readsTerm_eq hy hy3
  obtain ⟨hw1, he1⟩ := hP1.mp hs1; obtain ⟨hw2, he2⟩ := hP2.mp hs2; have hpos := hP3.mp hs3
  exact hgoal (hC.mpr ⟨by simp [hdi, VLevel.WF, hw1, hw2], fun ns hag => by
    have hbp : (denLevel (instF σ' tb)).eval ns ≠ 0 := by
      have := hpos (ns.map Nat.pred); rw [he2 ns hag] at this; omega
    simp [hdi, hdj, VLevel.eval, Lean.Nat.imax, hbp, he1 ns hag, he2 ns hag]⟩)

theorem ax_19_leBase (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 19 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, h0, _, hC⟩ := reads_le σ' E eqs hreadC
  have hd0 := reads_base σ' h0
  exact hgoal (hC.mpr fun _ => by simp [hd0, VLevel.eval])

theorem ax_20_leParam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 20 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_le σ' E eqs hreadC
  obtain rfl := readsTerm_eq ha hb
  exact hgoal (hC.mpr fun _ => Nat.le_refl _)

theorem ax_21_leSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 21 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hsa, hsb, hC⟩ := reads_le σ' E eqs hreadC
  obtain ⟨_, ha, hd1⟩ := reads_succ σ' hsa; obtain ⟨_, hb, hd2⟩ := reads_succ σ' hsb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, ha1, hb1, hP1⟩ := reads_le σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr fun ns => by simp [hd1, hd2, VLevel.eval]; exact hP1.mp hs1 ns)

theorem ax_22_leRaise (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 22 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hsb, hC⟩ := reads_le σ' E eqs hreadC
  obtain ⟨_, hb, hds⟩ := reads_succ σ' hsb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, ha1, hb1, hP1⟩ := reads_le σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr fun ns => by simp [hds, VLevel.eval]; exact Nat.le_succ_of_le (hP1.mp hs1 ns))

theorem ax_23_leJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 23 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hab, hc, hC⟩ := reads_le σ' E eqs hreadC
  obtain ⟨_, _, ha, hb, hdj⟩ := reads_join σ' hab
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, ha1, hc1, hP1⟩ := reads_le σ' E eqs hr1
  obtain ⟨_, _, hb2, hc2, hP2⟩ := reads_le σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hc hc1; obtain rfl := readsTerm_eq hc hc2
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval]; exact ⟨hP1.mp hs1 ns, hP2.mp hs2 ns⟩)

theorem ax_24_leLeft (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 24 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hbc, hC⟩ := reads_le σ' E eqs hreadC
  obtain ⟨_, _, hb, _, hdj⟩ := reads_join σ' hbc
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, ha1, hb1, hP1⟩ := reads_le σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval]; exact Or.inl (hP1.mp hs1 ns))

theorem ax_25_leRight (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 25 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hbc, hC⟩ := reads_le σ' E eqs hreadC
  obtain ⟨_, _, _, hc, hdj⟩ := reads_join σ' hbc
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, ha1, hc1, hP1⟩ := reads_le σ' E eqs hr1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hc hc1
  exact hgoal (hC.mpr fun ns => by simp [hdj, VLevel.eval]; exact Or.inr (hP1.mp hs1 ns))

theorem ax_26_leaf (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 26 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, h0, hm, ha, hb, hC⟩ := reads_split σ' E eqs hreadC
  have hd0 := reads_zero σ' h0
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hr4, hs4⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, hm1, ha1, hx1, hP1⟩ := reads_branch σ' E eqs hr1
  obtain ⟨_, _, _, hm2, hb2, hy2, hP2⟩ := reads_branch σ' E eqs hr2
  obtain ⟨_, _, hx3, hy3, hP3⟩ := reads_le σ' E eqs hr3
  obtain ⟨_, _, hy4, hx4, hP4⟩ := reads_le σ' E eqs hr4
  obtain rfl := readsTerm_eq hm hm1; obtain rfl := readsTerm_eq hm hm2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hx1 hx3; obtain rfl := readsTerm_eq hx1 hx4
  obtain rfl := readsTerm_eq hy2 hy3; obtain rfl := readsTerm_eq hy2 hy4
  obtain ⟨hwa, hea⟩ := hP1.mp hs1; obtain ⟨hwb, heb⟩ := hP2.mp hs2
  refine hgoal (hC.mpr ⟨by simpa [hd0] using hwa, by simpa [hd0] using hwb, fun ns hag => ?_⟩)
  rw [hd0] at hag; rw [← hea ns hag, ← heb ns hag]
  exact Nat.le_antisymm (hP3.mp hs3 _) (hP4.mp hs4 _)

theorem ax_27_fork (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 27 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, tm, _, _, hsn, hm, ha, hb, hC⟩ := reads_split σ' E eqs hreadC
  obtain ⟨tn, hn, hdn⟩ := reads_next σ' hsn
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, tm1, _, _, hn1, hm1, ha1, hb1, hP1⟩ := reads_split σ' E eqs hr1
  obtain ⟨_, _, _, _, hn2, hm2, ha2, hb2, hP2⟩ := reads_split σ' E eqs hr2
  obtain ⟨_, hm1', hdm1⟩ := reads_off σ' hm1; obtain ⟨_, hm2', hdm2⟩ := reads_on σ' hm2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hm hm1'; obtain rfl := readsTerm_eq hm hm2'
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq ha ha2
  obtain rfl := readsTerm_eq hb hb1; obtain rfl := readsTerm_eq hb hb2
  obtain ⟨hwa1, hwb1, hev1⟩ := hP1.mp hs1; obtain ⟨_, _, hev2⟩ := hP2.mp hs2
  have hlen : denNum (instF σ' tn) + 1 + (denMask (instF σ' tm)).length =
      denNum (instF σ' tn) + (denMask (instF σ' tm1)).length := by simp [hdm1]; omega
  refine hgoal (hC.mpr ⟨by rw [hdn, hlen]; exact hwa1, by rw [hdn, hlen]; exact hwb1, fun ns hag => ?_⟩)
  rw [hdn] at hag
  cases hbit : decide (0 < ns.getD (denNum (instF σ' tn)) 0)
  · apply hev1 ns; rintro (_ | i) b hb'
    · rw [hdm1] at hb'; simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'; subst hb'
      simpa using hbit.symm
    · rw [hdm1] at hb'; rw [List.getElem?_cons_succ] at hb'
      have h := hag i b hb'; rwa [show i + (denNum (instF σ' tn) + 1) = i + 1 + denNum (instF σ' tn) by omega] at h
  · apply hev2 ns; rintro (_ | i) b hb'
    · rw [hdm2] at hb'; simp only [List.getElem?_cons_zero, Option.some.injEq] at hb'; subst hb'
      simpa using hbit.symm
    · rw [hdm2] at hb'; rw [List.getElem?_cons_succ] at hb'
      have h := hag i b hb'; rwa [show i + (denNum (instF σ' tn) + 1) = i + 1 + denNum (instF σ' tn) by omega] at h

theorem ax_28_byCases (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 28 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hn, ha, hb, hC⟩ := reads_equiv σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, hn1, hm1, ha1, hb1, hP1⟩ := reads_split σ' E eqs hr1
  have hdm := reads_start σ' hm1
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain ⟨hwa, hwb, hev⟩ := hP1.mp hs1
  simp only [hdm, List.length_nil, Nat.add_zero] at hwa hwb
  exact hgoal (hC.mpr ⟨hwa, hwb, VLevel.equiv_def.mpr fun ns => hev ns (by simp [hdm, Universe.agrees])⟩)

theorem ax_29_belowZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 29 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, h0, hsn, hC⟩ := reads_below σ' E eqs hreadC
  have hd0 := reads_zero σ' h0; obtain ⟨_, _, hdn⟩ := reads_next σ' hsn
  exact hgoal (hC.mpr (by omega))

theorem ax_30_belowNext (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 30 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hsi, hsn, hC⟩ := reads_below σ' E eqs hreadC
  obtain ⟨_, hi, hdi⟩ := reads_next σ' hsi; obtain ⟨_, hn, hdn⟩ := reads_next σ' hsn
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hi1, hn1, hP1⟩ := reads_below σ' E eqs hr1
  obtain rfl := readsTerm_eq hi hi1; obtain rfl := readsTerm_eq hn hn1
  have hlt := hP1.mp hs1; exact hgoal (hC.mpr (by omega))

theorem ax_31_levelZero (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 31 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hC⟩ := reads_equiv σ' E eqs hreadC
  have hda := reads_base σ' ha; have hdb := reads_base σ' hb
  exact hgoal (hC.mpr ⟨by simp [hda, VLevel.WF], by simp [hdb, VLevel.WF], by rw [hda, hdb]; rfl⟩)

theorem ax_32_levelParam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 32 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hn, hp1, hp2, hC⟩ := reads_equiv σ' E eqs hreadC
  obtain ⟨_, hi, hdp1⟩ := reads_param σ' hp1; obtain rfl := readsTerm_eq hp1 hp2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, hi1, hn1, hP1⟩ := reads_below σ' E eqs hr1
  obtain rfl := readsTerm_eq hi hi1; obtain rfl := readsTerm_eq hn hn1
  exact hgoal (hC.mpr ⟨by simp [hdp1, VLevel.WF, hP1.mp hs1], by simp [hdp1, VLevel.WF, hP1.mp hs1], rfl⟩)

theorem ax_33_levelSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 33 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hn, hsa, hsb, hC⟩ := reads_equiv σ' E eqs hreadC
  obtain ⟨_, ha, hd1⟩ := reads_succ σ' hsa; obtain ⟨_, hb, hd2⟩ := reads_succ σ' hsb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hn1, ha1, hb1, hP1⟩ := reads_equiv σ' E eqs hr1
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain ⟨hwa, hwb, heq⟩ := hP1.mp hs1
  exact hgoal (hC.mpr ⟨by simp [hd1, VLevel.WF, hwa], by simp [hd2, VLevel.WF, hwb],
    VLevel.equiv_def.mpr fun ns => by simp [hd1, hd2, VLevel.eval, VLevel.equiv_def.mp heq ns]⟩)

theorem ax_34_levelJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 34 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hn, hac, hbd, hC⟩ := reads_equiv σ' E eqs hreadC
  obtain ⟨_, _, ha, hc, hd1⟩ := reads_join σ' hac; obtain ⟨_, _, hb, hd, hd2⟩ := reads_join σ' hbd
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hn1, ha1, hb1, hP1⟩ := reads_equiv σ' E eqs hr1
  obtain ⟨_, _, _, hn2, hc2, hd2', hP2⟩ := reads_equiv σ' E eqs hr2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hc hc2; obtain rfl := readsTerm_eq hd hd2'
  obtain ⟨hwa, hwb, he1⟩ := hP1.mp hs1; obtain ⟨hwc, hwd, he2⟩ := hP2.mp hs2
  exact hgoal (hC.mpr ⟨by simp [hd1, VLevel.WF, hwa, hwc], by simp [hd2, VLevel.WF, hwb, hwd],
    VLevel.equiv_def.mpr fun ns => by
      simp [hd1, hd2, VLevel.eval, VLevel.equiv_def.mp he1 ns, VLevel.equiv_def.mp he2 ns]⟩)

theorem ax_35_levelImp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 35 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hn, hac, hbd, hC⟩ := reads_equiv σ' E eqs hreadC
  obtain ⟨_, _, ha, hc, hd1⟩ := reads_imax σ' hac; obtain ⟨_, _, hb, hd, hd2⟩ := reads_imax σ' hbd
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hn1, ha1, hb1, hP1⟩ := reads_equiv σ' E eqs hr1
  obtain ⟨_, _, _, hn2, hc2, hd2', hP2⟩ := reads_equiv σ' E eqs hr2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hc hc2; obtain rfl := readsTerm_eq hd hd2'
  obtain ⟨hwa, hwb, he1⟩ := hP1.mp hs1; obtain ⟨hwc, hwd, he2⟩ := hP2.mp hs2
  exact hgoal (hC.mpr ⟨by simp [hd1, VLevel.WF, hwa, hwc], by simp [hd2, VLevel.WF, hwb, hwd],
    VLevel.equiv_def.mpr fun ns => by
      simp [hd1, hd2, VLevel.eval, VLevel.equiv_def.mp he1 ns, VLevel.equiv_def.mp he2 ns]⟩)

/-! ## Section 3: Group 2 — Level Lists, Selection, and Level Instantiation (`36..53`, 18 axioms) -/

theorem ax_36_levelsNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 36 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, hk, hxs, hys, hC⟩ := reads_sameLevels σ' E eqs hreadC
  have hdk := reads_zero σ' hk; have hdx := reads_nil σ' hxs; have hdy := reads_nil σ' hys
  exact hgoal (hC.mpr ⟨by simp [hdx, hdk], by simp [hdy, hdk], by simp [hdx], by simp [hdy], by simp [hdx, hdy]⟩)

theorem ax_37_levelsCons (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 37 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hn, hsk, hxs, hys, hC⟩ := reads_sameLevels σ' E eqs hreadC
  obtain ⟨_, hk, hdk⟩ := reads_next σ' hsk
  obtain ⟨_, _, ha, hxs0, hdx⟩ := reads_cons σ' hxs; obtain ⟨_, _, hb, hys0, hdy⟩ := reads_cons σ' hys
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hn1, ha1, hb1, hP1⟩ := reads_equiv σ' E eqs hr1
  obtain ⟨_, _, _, _, hn2, hk2, hxs2, hys2, hP2⟩ := reads_sameLevels σ' E eqs hr2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hk hk2; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hxs0 hxs2; obtain rfl := readsTerm_eq hys0 hys2
  obtain ⟨hwa, hwb, heq⟩ := hP1.mp hs1; obtain ⟨hlx, hly, hwx, hwy, hf2⟩ := hP2.mp hs2
  exact hgoal (hC.mpr ⟨by simp [hdx, hdk, hlx], by simp [hdy, hdk, hly],
    by intro l hl; rw [hdx] at hl; rcases List.mem_cons.mp hl with rfl | hl'; exact hwa; exact hwx l hl',
    by intro l hl; rw [hdy] at hl; rcases List.mem_cons.mp hl with rfl | hl'; exact hwb; exact hwy l hl',
    by rw [hdx, hdy]; exact .cons heq hf2⟩)

theorem ax_38_selNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 38 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, _, ha, hC⟩ := reads_select σ' E eqs hreadC
  have hdx := reads_nil σ' hxs; have hda := reads_base σ' ha
  exact hgoal (hC.mpr (by simp [hdx, hda]))

theorem ax_39_selHere (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 39 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hi, ha, hC⟩ := reads_select σ' E eqs hreadC
  obtain ⟨_, _, ha0, _, hdx⟩ := reads_cons σ' hxs; have hdi := reads_zero σ' hi
  obtain rfl := readsTerm_eq ha ha0
  exact hgoal (hC.mpr (by simp [hdx, hdi]))

theorem ax_40_selNext (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 40 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hsi, ha, hC⟩ := reads_select σ' E eqs hreadC
  obtain ⟨_, _, _, hxs0, hdx⟩ := reads_cons σ' hxs; obtain ⟨_, hi, hdi⟩ := reads_next σ' hsi
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hxs1, hi1, ha1, hP1⟩ := reads_select σ' E eqs hr1
  obtain rfl := readsTerm_eq hxs0 hxs1; obtain rfl := readsTerm_eq hi hi1; obtain rfl := readsTerm_eq ha ha1
  exact hgoal (hC.mpr (by simpa [hdx, hdi] using hP1.mp hs1))

theorem ax_41_instBase (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 41 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hC⟩ := reads_inst σ' E eqs hreadC
  have hda := reads_base σ' ha; have hdb := reads_base σ' hb
  exact hgoal (hC.mpr (by simp [hda, hdb, VLevel.inst]))

theorem ax_42_instParam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 42 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hp, hb, hC⟩ := reads_inst σ' E eqs hreadC
  obtain ⟨_, hi, hdp⟩ := reads_param σ' hp
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hxs1, hi1, hb1, hP1⟩ := reads_select σ' E eqs hr1
  obtain rfl := readsTerm_eq hxs hxs1; obtain rfl := readsTerm_eq hi hi1; obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr (by simpa [hdp, VLevel.inst] using hP1.mp hs1))

theorem ax_43_instSucc (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 43 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hsa, hsb, hC⟩ := reads_inst σ' E eqs hreadC
  obtain ⟨_, ha, hd1⟩ := reads_succ σ' hsa; obtain ⟨_, hb, hd2⟩ := reads_succ σ' hsb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hxs1, ha1, hb1, hP1⟩ := reads_inst σ' E eqs hr1
  obtain rfl := readsTerm_eq hxs hxs1; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  exact hgoal (hC.mpr (by simp [hd1, hd2, VLevel.inst, hP1.mp hs1]))

theorem ax_44_instJoin (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 44 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hac, hbd, hC⟩ := reads_inst σ' E eqs hreadC
  obtain ⟨_, _, ha, hc, hd1⟩ := reads_join σ' hac; obtain ⟨_, _, hb, hd, hd2⟩ := reads_join σ' hbd
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hxs1, ha1, hb1, hP1⟩ := reads_inst σ' E eqs hr1
  obtain ⟨_, _, _, hxs2, hc2, hd2', hP2⟩ := reads_inst σ' E eqs hr2
  obtain rfl := readsTerm_eq hxs hxs1; obtain rfl := readsTerm_eq hxs hxs2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hc hc2; obtain rfl := readsTerm_eq hd hd2'
  exact hgoal (hC.mpr (by simp [hd1, hd2, VLevel.inst, hP1.mp hs1, hP2.mp hs2]))

theorem ax_45_instImp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 45 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hac, hbd, hC⟩ := reads_inst σ' E eqs hreadC
  obtain ⟨_, _, ha, hc, hd1⟩ := reads_imax σ' hac; obtain ⟨_, _, hb, hd, hd2⟩ := reads_imax σ' hbd
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hxs1, ha1, hb1, hP1⟩ := reads_inst σ' E eqs hr1
  obtain ⟨_, _, _, hxs2, hc2, hd2', hP2⟩ := reads_inst σ' E eqs hr2
  obtain rfl := readsTerm_eq hxs hxs1; obtain rfl := readsTerm_eq hxs hxs2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hc hc2; obtain rfl := readsTerm_eq hd hd2'
  exact hgoal (hC.mpr (by simp [hd1, hd2, VLevel.inst, hP1.mp hs1, hP2.mp hs2]))

theorem ax_46_instNil (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 46 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hys, hzs, hC⟩ := reads_instList σ' E eqs hreadC
  have hdy := reads_nil σ' hys; have hdz := reads_nil σ' hzs
  exact hgoal (hC.mpr (by simp [hdy, hdz]))

theorem ax_47_instCons (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 47 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hxs, hys, hzs, hC⟩ := reads_instList σ' E eqs hreadC
  obtain ⟨_, _, ha, hys0, hdy⟩ := reads_cons σ' hys; obtain ⟨_, _, hb, hzs0, hdz⟩ := reads_cons σ' hzs
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hxs1, ha1, hb1, hP1⟩ := reads_inst σ' E eqs hr1
  obtain ⟨_, _, _, hxs2, hys2, hzs2, hP2⟩ := reads_instList σ' E eqs hr2
  obtain rfl := readsTerm_eq hxs hxs1; obtain rfl := readsTerm_eq hxs hxs2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain rfl := readsTerm_eq hys0 hys2; obtain rfl := readsTerm_eq hzs0 hzs2
  exact hgoal (hC.mpr (by simp [hdy, hdz, hP1.mp hs1, hP2.mp hs2]))

theorem ax_48_instVar (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 48 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, ha, hb, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain rfl := readsTerm_eq ha hb
  obtain ⟨x, _, hvar⟩ := bvar_depth0_inst σ' (ax_bound_mem hax) (by rw [ax_arg_eq hax 0]; rfl) ha
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hvar] at he ⊢
  obtain ⟨i, hρ, rfl⟩ := evalExpr_inv_var he
  exact .var hρ

theorem ax_49_instSort (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 49 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hua, hub, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, ha, hda⟩ := reads_univ σ' hua; obtain ⟨_, hb, hdb⟩ := reads_univ σ' hub
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hls1, ha1, hb1, hP1⟩ := reads_inst σ' E eqs hr1
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hda] at he; rw [hdb]
  obtain rfl := evalExpr_inv_univ he
  change EvalExpr ρ (mkFUniv _) (.sort ((denLevel _).inst (denLevels _)))
  rw [← hP1.mp hs1]; exact .univ

theorem ax_50_instConst (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 50 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hca, hcb, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, _, hc1, hys, hda⟩ := reads_constant σ' hca
  obtain ⟨_, _, hc2, hzs, hdb⟩ := reads_constant σ' hcb
  obtain rfl := readsTerm_eq hc1 hc2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hls1, hys1, hzs1, hP1⟩ := reads_instList σ' E eqs hr1
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq hys hys1; obtain rfl := readsTerm_eq hzs hzs1
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hda] at he; rw [hdb]
  obtain ⟨nm, hnm, rfl⟩ := evalExpr_inv_const he
  simp only [Spec.Expr.instL]
  rw [← hP1.mp hs1]; exact .constant hnm

theorem ax_51_instApp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 51 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hfa, hgb, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, _, hf, ha, hda⟩ := reads_app σ' hfa; obtain ⟨_, _, hg, hb, hdb⟩ := reads_app σ' hgb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hls1, hf1, hg1, hP1⟩ := reads_instExpr σ' E eqs hr1
  obtain ⟨_, _, _, hls2, ha2, hb2, hP2⟩ := reads_instExpr σ' E eqs hr2
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq hls hls2
  obtain rfl := readsTerm_eq hf hf1; obtain rfl := readsTerm_eq hg hg1
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq hb hb2
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hda] at he; rw [hdb]
  obtain ⟨ef, ea, h1, h2, rfl⟩ := evalExpr_inv_app he
  exact .app (hP1.mp hs1 ρ ef h1) (hP2.mp hs2 ρ ea h2)

theorem ax_52_instLam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 52 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hl1, hl2, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_lam σ' hl1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_lam σ' hl2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hls1, hA1', hA2', hP1⟩ := reads_instExpr σ' E eqs hr1
  obtain ⟨_, _, _, hls2, hb1_0, hb2_0, hP2⟩ := reads_instExpr σ' E eqs hr2
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq hls hls2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA2 hA2'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨hno1, hop1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hx hb1_0 hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 5]; rfl) hx hb2_0 hb2
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hd1] at he; rw [hd2]
  obtain ⟨eA, eb, hAev, hbev, rfl⟩ := evalExpr_inv_lam he
  have hb0 := ((EvalExpr.openAt_iff hΓ hno1).mp hbev); rw [hop1] at hb0
  have hb2' := hP2.mp hs2 (pushVar x ρ) eb hb0
  rw [← hop2] at hb2'
  exact .lam (hP1.mp hs1 ρ eA hAev) ((EvalExpr.openAt_iff hΓ hno2).mpr hb2')

theorem ax_53_instPi (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 53 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hls, hp1, hp2, hC⟩ := reads_instExpr σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_pi σ' hp1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_pi σ' hp2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, hls1, hA1', hA2', hP1⟩ := reads_instExpr σ' E eqs hr1
  obtain ⟨_, _, _, hls2, hb1_0, hb2_0, hP2⟩ := reads_instExpr σ' E eqs hr2
  obtain rfl := readsTerm_eq hls hls1; obtain rfl := readsTerm_eq hls hls2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA2 hA2'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨hno1, hop1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hx hb1_0 hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 5]; rfl) hx hb2_0 hb2
  refine hgoal (hC.mpr fun ρ e he => ?_)
  rw [hd1] at he; rw [hd2]
  obtain ⟨eA, eb, hAev, hbev, rfl⟩ := evalExpr_inv_pi he
  have hb0 := ((EvalExpr.openAt_iff hΓ hno1).mp hbev); rw [hop1] at hb0
  have hb2' := hP2.mp hs2 (pushVar x ρ) eb hb0
  rw [← hop2] at hb2'
  exact .pi (hP1.mp hs1 ρ eA hAev) ((EvalExpr.openAt_iff hΓ hno2).mpr hb2')

/-! ## Section 4: Group 3 — Substitution and Scope Lookup (`54..60`, 7 axioms) -/

theorem ax_54_substVar (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 54 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hb, hr, hC⟩ := reads_subst σ' E eqs hreadC
  obtain rfl := readsTerm_eq ha hr
  have hzero := bvar_depth1_zero σ' hb
  exact hgoal (hC.mpr ((congrArg (subst0 _) hzero).trans (subst0_var_zero _)).symm)

theorem ax_55_substFresh (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 55 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, hb1, hb0, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨_, _, hwk, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 2]; rfl) hx hb0 hb1
  have hweq := hwk (by decide) (ax_bound_mem hax (u := 0))
  exact hgoal (hC.mpr ((congrArg (subst0 _) hweq).trans (subst0_weaken _ _)).symm)

theorem ax_56_substApp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 56 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hbf, hrg, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨_, _, hf1, hb1, hd1⟩ := reads_app σ' hbf; obtain ⟨_, _, hf2, hb2, hd2⟩ := reads_app σ' hrg
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ha1, hf1', hf2', hP1⟩ := reads_subst σ' E eqs hr1
  obtain ⟨_, _, _, ha2, hb1', hb2', hP2⟩ := reads_subst σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq ha ha2
  obtain rfl := readsTerm_eq hf1 hf1'; obtain rfl := readsTerm_eq hf2 hf2'
  obtain rfl := readsTerm_eq hb1 hb1'; obtain rfl := readsTerm_eq hb2 hb2'
  exact hgoal (hC.mpr (hd2.trans ((congrArg₂ mkFApp (hP1.mp hs1) (hP2.mp hs2)).trans
    ((subst0_app _ _ _).symm.trans (congrArg (subst0 _) hd1.symm)))))

theorem ax_57_substLam (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 57 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hl1, hl2, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb2, hd1⟩ := reads_lam σ' hl1; obtain ⟨_, _, hA'0, hb'1, hd2⟩ := reads_lam σ' hl2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ha1, hA1', hA'0', hP1⟩ := reads_subst σ' E eqs hr1
  obtain ⟨_, _, _, ha2, hb1, hb'0, hP2⟩ := reads_subst σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq ha ha2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA'0 hA'0'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨y, hy⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 1)) (by rw [ax_arg_eq hax 1]; rfl)
  have hnoA := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 2]; rfl) ha (ax_bound_mem hax (u := 1)) (by decide) hy
  obtain ⟨hnoB2, hopB2⟩ := rvar_depth2_link hre σ' (by rw [ax_arg_eq hax 5]; rfl) (by decide) hx hy hb1 hb2
  obtain ⟨hnoB'1, hopB'1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 6]; rfl) hy hb'0 hb'1
  have hbody := subst_binder_step hnoA hnoB2 hnoB'1 (by rw [hopB'1, hopB2]; exact hP2.mp hs2)
  exact hgoal (hC.mpr (hd2.trans ((congrArg₂ mkFLam (hP1.mp hs1) hbody.symm).trans
    (congrArg (subst0 _) hd1.symm))))

theorem ax_58_substPi (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 58 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, ha, hp1, hp2, hC⟩ := reads_subst σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb2, hd1⟩ := reads_pi σ' hp1; obtain ⟨_, _, hA'0, hb'1, hd2⟩ := reads_pi σ' hp2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, ha1, hA1', hA'0', hP1⟩ := reads_subst σ' E eqs hr1
  obtain ⟨_, _, _, ha2, hb1, hb'0, hP2⟩ := reads_subst σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq ha ha2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA'0 hA'0'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨y, hy⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 1)) (by rw [ax_arg_eq hax 1]; rfl)
  have hnoA := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 2]; rfl) ha (ax_bound_mem hax (u := 1)) (by decide) hy
  obtain ⟨hnoB2, hopB2⟩ := rvar_depth2_link hre σ' (by rw [ax_arg_eq hax 5]; rfl) (by decide) hx hy hb1 hb2
  obtain ⟨hnoB'1, hopB'1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 6]; rfl) hy hb'0 hb'1
  have hbody := subst_binder_step hnoA hnoB2 hnoB'1 (by rw [hopB'1, hopB2]; exact hP2.mp hs2)
  exact hgoal (hC.mpr (hd2.trans ((congrArg₂ mkFPi (hP1.mp hs1) hbody.symm).trans
    (congrArg (subst0 _) hd1.symm))))

theorem ax_59_here (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 59 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hG, hx, hA, hC⟩ := reads_lookup σ' E eqs hreadC
  obtain ⟨_, _, _, hG0, hx0, hA0, hdG⟩ := reads_push σ' hG
  obtain rfl := readsTerm_eq hx hx0; obtain rfl := readsTerm_eq hA hA0
  obtain ⟨x, hlkX, hvarX⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl) hx
  have hnoA := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 2]; rfl) hA (ax_bound_mem hax (u := 0)) (by decide) hlkX
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  rw [hdG, hvarX] at hsc; rw [hvarX]
  obtain ⟨ΓL', ρ', eA, rfl, rfl, _, _, hAev⟩ := readsScope_inv_push hsc
  exact ⟨0, eA.lift, .var (by simp [pushVar, (sameVar_fsig_eq x x).trans (sameVar_self x)]),
    EvalExpr.pushVar_of_not_freeIn hΓ hnoA hAev, .zeroC⟩

theorem ax_60_there (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 60 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, hG, hx, hA, hC⟩ := reads_lookup σ' E eqs hreadC
  obtain ⟨_, _, _, hG0, hy, hB, hdG⟩ := reads_push σ' hG
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hG1, hx1, hA1, hP1⟩ := reads_lookup σ' E eqs hr1
  obtain rfl := readsTerm_eq hG0 hG1; obtain rfl := readsTerm_eq hx hx1; obtain rfl := readsTerm_eq hA hA1
  obtain ⟨x, hlkX, hvarX⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl) hx
  obtain ⟨y, hlkY, hvarY⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 1)) (by rw [ax_arg_eq hax 1]; rfl) hy
  have hne : sameVar (S := FSig T) x y = false := by
    refine (sameVar_fsig_eq x y).trans ?_
    cases hsv : sameVar x y with
    | false => rfl
    | true => exact absurd (assign.inj 0 1 exprSort exprSort x y hlkX hlkY hsv) (by decide)
  have hnoA := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 3]; rfl) hA (ax_bound_mem hax (u := 1)) (by decide) hlkY
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  rw [hdG, hvarY] at hsc; rw [hvarX]
  obtain ⟨ΓL', ρ', eB, rfl, rfl, hsc', _, _⟩ := readsScope_inv_push hsc
  obtain ⟨i, eA, hxev, hAev, hlk⟩ := hP1.mp hs1 ΓL' ρ' hsc'
  rw [hvarX] at hxev
  obtain ⟨j, hρx, hjeq⟩ := evalExpr_inv_var hxev; cases hjeq
  exact ⟨i + 1, eA.lift, .var (by simp [pushVar, hne, hρx]),
    EvalExpr.pushVar_of_not_freeIn hΓ hnoA hAev, .succ hlk⟩

/-! ## Section 5: Group 4 — The 13 Lean Typing / Definitional Equality Rules (`61..73`, 13 axioms) -/

theorem ax_61_var (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 61 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, _, hG, hx1, hx2, hA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain rfl := readsTerm_eq hx1 hx2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hG1, hx', hA1, hP1⟩ := reads_lookup σ' E eqs hr1
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hx1 hx'; obtain rfl := readsTerm_eq hA hA1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨i, eA, hxev, hAev, hlk⟩ := hP1.mp hs1 ΓL ρ hsc
  exact ⟨.bvar i, .bvar i, eA, hxev, hxev, hAev, .bvar hlk⟩

theorem ax_62_symm (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 62 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hb, ha, hA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, ha1, hb1, hA1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hG hG1
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1; obtain rfl := readsTerm_eq hA hA1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ea, eb, eA, hae, hbe, hAe, hdef⟩ := hP1.mp hs1 ΓL ρ hsc
  exact ⟨eb, ea, eA, hbe, hae, hAe, .symm hdef⟩

theorem ax_63_trans (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 63 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, ha, hc, hA, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, ha1, hb1, hA1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, hb2, hc2, hA2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb1 hb2; obtain rfl := readsTerm_eq hc hc2
  obtain rfl := readsTerm_eq hA hA1; obtain rfl := readsTerm_eq hA hA2
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ea, eb₁, eA₁, hae, hb₁e, hA₁e, hd1⟩ := hP1.mp hs1 ΓL ρ hsc
  obtain ⟨eb₂, ec, eA₂, hb₂e, hce, hA₂e, hd2⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hb₁e hb₂e; cases EvalExpr.unique hA₁e hA₂e
  exact ⟨ea, ec, eA₁, hae, hce, hA₁e, .trans hd1 hd2⟩

theorem ax_64_sortEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 64 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, _, hn, _, hua, hub, husa, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, ha, hda⟩ := reads_univ σ' hua; obtain ⟨_, hb, hdb⟩ := reads_univ σ' hub
  obtain ⟨_, hsa, hdsa⟩ := reads_univ σ' husa; obtain ⟨_, ha', hds⟩ := reads_succ σ' hsa
  obtain rfl := readsTerm_eq ha ha'
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hn1, ha1, hb1, hP1⟩ := reads_equiv σ' E eqs hr1
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb hb1
  obtain ⟨hwa, hwb, heq⟩ := hP1.mp hs1
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  refine ⟨.sort _, .sort _, .sort (.succ _), ?_, ?_, ?_, .sortDF hwa hwb heq⟩
  · rw [hda]; exact .univ
  · rw [hdb]; exact .univ
  · rw [hdsa, ← hds]; exact .univ

theorem ax_65_constEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 65 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, _, hc1, hc2, hR, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hnm1, hxs, hd1⟩ := reads_constant σ' hc1; obtain ⟨_, _, hnm2, hys, hd2⟩ := reads_constant σ' hc2
  obtain rfl := readsTerm_eq hnm1 hnm2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, hw1, hnm3, hk1, hT1, hP1⟩ := reads_has σ' E eqs hr1
  obtain ⟨_, _, _, _, hn2, hk2, hxs2, hys2, hP2⟩ := reads_sameLevels σ' E eqs hr2
  obtain ⟨_, _, _, hxs3, hT3, hR3, hP3⟩ := reads_instExpr σ' E eqs hr3
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hnm1 hnm3; obtain rfl := readsTerm_eq hk1 hk2
  obtain rfl := readsTerm_eq hxs hxs2; obtain rfl := readsTerm_eq hxs hxs3
  obtain rfl := readsTerm_eq hys hys2; obtain rfl := readsTerm_eq hT1 hT3; obtain rfl := readsTerm_eq hR hR3
  obtain ⟨nm, ci, hdenNm, hconst, hallow, huv, _, hlwf, hTev⟩ := hP1.mp hs1
  obtain ⟨hlx, _, hwx, hwy, hf2⟩ := hP2.mp hs2
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  refine ⟨.const nm _, .const nm _, ci.type.instL _, ?_, ?_, hP3.mp hs3 ρ ci.type (hTev ρ),
    .constDF hconst hallow hlwf hwx hwy (hlx.trans huv.symm) hf2⟩
  · rw [hd1]; exact .constant hdenNm
  · rw [hd2]; exact .constant hdenNm

theorem ax_66_appEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 66 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, tR, hw, hn, hG, hfa, hgb, hR, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hf, ha, hd1⟩ := reads_app σ' hfa; obtain ⟨_, _, hg, hb, hd2⟩ := reads_app σ' hgb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hf1, hg1, hpi1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, hA1, hB1, hdpi⟩ := reads_pi σ' hpi1
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, ha2, hb2, hA2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, _, ha3, hB3, hR3, hP3⟩ := reads_subst σ' E eqs hr3
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq hf hf1; obtain rfl := readsTerm_eq hg hg1
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq ha ha3; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hA1 hA2; obtain rfl := readsTerm_eq hB1 hB3; obtain rfl := readsTerm_eq hR hR3
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ef, eg, ePi, hfe, hge, hPie, hdf⟩ := hP1.mp hs1 ΓL ρ hsc
  rw [hdpi] at hPie
  obtain ⟨eA, eB, hAe, hBe, rfl⟩ := evalExpr_inv_pi hPie
  obtain ⟨ea, eb, eA', hae, hbe, hAe', hda⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hAe hAe'
  have hRe : EvalExpr ρ (instF σ' tR) (eB.inst ea) := by
    rw [hP3.mp hs3]; exact EvalExpr.subst0_sound hΓ hae hBe
  exact ⟨.app ef ea, .app eg eb, eB.inst ea, by rw [hd1]; exact .app hfe hae,
    by rw [hd2]; exact .app hge hbe, hRe, .appDF hdf hda⟩

theorem ax_67_lamEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 67 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hl1, hl2, hpi, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_lam σ' hl1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_lam σ' hl2
  obtain ⟨_, _, hA3, hB1, hdpi⟩ := reads_pi σ' hpi
  obtain rfl := readsTerm_eq hA1 hA3
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hA1', hA2', hu1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, hdu⟩ := reads_univ σ' hu1
  obtain ⟨_, _, tGp, _, _, _, hw2, hn2, hGp, hb1_0, hb2_0, hB_0, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, _, hG2, hx2, hA2'', hdGp⟩ := reads_push σ' hGp
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA1 hA2''; obtain rfl := readsTerm_eq hA2 hA2'
  obtain ⟨x, hx, hvarX⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl) hx2
  have hnoG := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 3]; rfl) hG (ax_bound_mem hax (u := 0)) (by decide) hx
  obtain ⟨hno6, hop6, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 6]; rfl) hx hb1_0 hb1
  obtain ⟨hno7, hop7, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 7]; rfl) hx hb2_0 hb2
  obtain ⟨hno8, hop8, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 8]; rfl) hx hB_0 hB1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eA, eA', eU, hAe, hAe', hUe, hdA⟩ := hP1.mp hs1 ΓL ρ hsc
  rw [hdu] at hUe; obtain rfl := evalExpr_inv_univ hUe
  have hsc' : ReadsScope (instF σ' tGp) (.cdecl eA :: ΓL) (pushVar x ρ) := by
    rw [hdGp, hvarX]; exact .push hsc (hsc.none_of_not_freeIn hnoG) hAe
  obtain ⟨eb, eb', eB, hb0e, hb'0e, hB0e, hdB⟩ := hP2.mp hs2 (.cdecl eA :: ΓL) (pushVar x ρ) hsc'
  rw [← hop6] at hb0e; rw [← hop7] at hb'0e; rw [← hop8] at hB0e
  exact ⟨.lam eA eb, .lam eA' eb', .forallE eA eB,
    by rw [hd1]; exact .lam hAe ((EvalExpr.openAt_iff hΓ hno6).mpr hb0e),
    by rw [hd2]; exact .lam hAe' ((EvalExpr.openAt_iff hΓ hno7).mpr hb'0e),
    by rw [hdpi]; exact .pi hAe ((EvalExpr.openAt_iff hΓ hno8).mpr hB0e),
    .lamDF hdA hdB⟩

theorem ax_68_piEq (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 68 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hp1, hp2, huim, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_pi σ' hp1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_pi σ' hp2
  obtain ⟨_, him, hduim⟩ := reads_univ σ' huim; obtain ⟨_, _, hu, hv, hdim⟩ := reads_imax σ' him
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hA1', hA2', hu1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, hu', hdu1⟩ := reads_univ σ' hu1
  obtain ⟨_, _, tGp, _, _, _, hw2, hn2, hGp, hb1_0, hb2_0, hv2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, _, hG2, hx2, hA2'', hdGp⟩ := reads_push σ' hGp
  obtain ⟨_, hv', hdv2⟩ := reads_univ σ' hv2
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA1 hA2''; obtain rfl := readsTerm_eq hA2 hA2'
  obtain rfl := readsTerm_eq hu hu'; obtain rfl := readsTerm_eq hv hv'
  obtain ⟨x, hx, hvarX⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl) hx2
  have hnoG := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 3]; rfl) hG (ax_bound_mem hax (u := 0)) (by decide) hx
  obtain ⟨hno6, hop6, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 6]; rfl) hx hb1_0 hb1
  obtain ⟨hno7, hop7, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 7]; rfl) hx hb2_0 hb2
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eA, eA', eU, hAe, hAe', hUe, hdA⟩ := hP1.mp hs1 ΓL ρ hsc
  rw [hdu1] at hUe; obtain rfl := evalExpr_inv_univ hUe
  have hsc' : ReadsScope (instF σ' tGp) (.cdecl eA :: ΓL) (pushVar x ρ) := by
    rw [hdGp, hvarX]; exact .push hsc (hsc.none_of_not_freeIn hnoG) hAe
  obtain ⟨eb, eb', eV, hb0e, hb'0e, hVe, hdB⟩ := hP2.mp hs2 (.cdecl eA :: ΓL) (pushVar x ρ) hsc'
  rw [hdv2] at hVe; obtain rfl := evalExpr_inv_univ hVe
  rw [← hop6] at hb0e; rw [← hop7] at hb'0e
  exact ⟨.forallE eA eb, .forallE eA' eb', .sort (.imax _ _),
    by rw [hd1]; exact .pi hAe ((EvalExpr.openAt_iff hΓ hno6).mpr hb0e),
    by rw [hd2]; exact .pi hAe' ((EvalExpr.openAt_iff hΓ hno7).mpr hb'0e),
    by rw [hduim, ← hdim]; exact .univ,
    .forallEDF hdA hdB⟩

theorem ax_69_conv (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 69 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, ha, hb, hB, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hA1, hB1, hu1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, hdu⟩ := reads_univ σ' hu1
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, ha2, hb2, hA2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq hb hb2
  obtain rfl := readsTerm_eq hA1 hA2; obtain rfl := readsTerm_eq hB hB1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨eA, eB, eU, hAe, hBe, hUe, hdAB⟩ := hP1.mp hs1 ΓL ρ hsc
  rw [hdu] at hUe; obtain rfl := evalExpr_inv_univ hUe
  obtain ⟨ea, eb, eA', hae, hbe, hAe', hdab⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hAe hAe'
  exact ⟨ea, eb, eB, hae, hbe, hBe, .defeqDF hdAB hdab⟩

theorem ax_70_beta (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 70 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, happ, hR, hS, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hlam, ha, hdapp⟩ := reads_app σ' happ; obtain ⟨_, _, hA, hb1, hdlam⟩ := reads_lam σ' hlam
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hr4, hs4⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, tGp, _, _, _, hw1, hn1, hGp, hb0, hb0', hB0, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, _, hG1, hx1, hA1, hdGp⟩ := reads_push σ' hGp
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, ha2, ha2', hA2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, _, ha3, hb3, hR3, hP3⟩ := reads_subst σ' E eqs hr3
  obtain ⟨_, _, _, ha4, hB1, hS4, hP4⟩ := reads_subst σ' E eqs hr4
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2
  obtain rfl := readsTerm_eq hA hA1; obtain rfl := readsTerm_eq hA hA2
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq ha ha2'
  obtain rfl := readsTerm_eq ha ha3; obtain rfl := readsTerm_eq ha ha4
  obtain rfl := readsTerm_eq hb0 hb0'; obtain rfl := readsTerm_eq hb1 hb3
  obtain rfl := readsTerm_eq hR hR3; obtain rfl := readsTerm_eq hS hS4
  obtain ⟨x, hx, hvarX⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl) hx1
  have hnoG := rvar_fresh_of_reads hre σ' (by rw [ax_arg_eq hax 3]; rfl) hG (ax_bound_mem hax (u := 0)) (by decide) hx
  obtain ⟨hno6, hop6, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 6]; rfl) hx hb0 hb1
  obtain ⟨hno7, hop7, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 7]; rfl) hx hB0 hB1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ea, ea', eA, hae, hae', hAe, hda⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hae hae'
  have hsc' : ReadsScope (instF σ' tGp) (.cdecl eA :: ΓL) (pushVar x ρ) := by
    rw [hdGp, hvarX]; exact .push hsc (hsc.none_of_not_freeIn hnoG) hAe
  obtain ⟨eb, eb', eB, hb0e, hb'0e, hB0e, hdb⟩ := hP1.mp hs1 (.cdecl eA :: ΓL) (pushVar x ρ) hsc'
  cases EvalExpr.unique hb0e hb'0e
  rw [← hop6] at hb0e; rw [← hop7] at hB0e
  have hb1e := (EvalExpr.openAt_iff hΓ hno6).mpr hb0e
  have hB1e := (EvalExpr.openAt_iff hΓ hno7).mpr hB0e
  exact ⟨.app (.lam eA eb) ea, eb.inst ea, eB.inst ea,
    by rw [hdapp, hdlam]; exact .app (.lam hAe hb1e) hae,
    by rw [hP3.mp hs3]; exact EvalExpr.subst0_sound hΓ hae hb1e,
    by rw [hP4.mp hs4]; exact EvalExpr.subst0_sound hΓ hae hB1e,
    .beta hdb hda⟩

theorem ax_71_eta (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 71 := by
  intro ax hax Γ hΓ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hlam, hf0, hpi, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, _, hA, happ, hdlam⟩ := reads_lam σ' hlam
  obtain ⟨_, _, hf1, hx1, hdapp⟩ := reads_app σ' happ
  obtain ⟨_, _, hA', hB, hdpi⟩ := reads_pi σ' hpi
  obtain rfl := readsTerm_eq hA hA'
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hf0', hf0'', hpi1, hP1⟩ := reads_eq σ' E eqs hr1
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hG hG1
  obtain rfl := readsTerm_eq hf0 hf0'; obtain rfl := readsTerm_eq hf0 hf0''; obtain rfl := readsTerm_eq hpi hpi1
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨_, _, hwk, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 5]; rfl) hx hf0 hf1
  have hfwk := hwk (by decide) (ax_bound_mem hax (u := 0))
  have hzero := bvar_depth1_zero σ' hx1
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ef, ef', ePi, hfe, hfe', hPie, hdf⟩ := hP1.mp hs1 ΓL ρ hsc
  cases EvalExpr.unique hfe hfe'
  have hPie0 := hPie; rw [hdpi] at hPie0
  obtain ⟨eA, eB, hAe, _, rfl⟩ := evalExpr_inv_pi hPie0
  refine ⟨.lam eA (.app ef.lift (.bvar 0)), ef, .forallE eA eB, ?_, hfe, hPie, .eta hdf⟩
  rw [hdlam]
  refine .lam hAe ?_
  exact hdapp.symm ▸ .app (hfwk.symm ▸ EvalExpr.weaken_pushGScope hΓ hfe) (hzero.symm ▸ EvalExpr.var rfl)

theorem ax_72_proofIrrel (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 72 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, hh1, hh2, hp, hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, hp1, hp1', hu0, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, h0, hdu0⟩ := reads_univ σ' hu0; have hd0 := reads_base σ' h0
  obtain ⟨_, _, _, _, _, _, hw2, hn2, hG2, hh1', hh1'', hp2, hP2⟩ := reads_eq σ' E eqs hr2
  obtain ⟨_, _, _, _, _, _, hw3, hn3, hG3, hh2', hh2'', hp3, hP3⟩ := reads_eq σ' E eqs hr3
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hw hw2; obtain rfl := readsTerm_eq hw hw3
  obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hn hn2; obtain rfl := readsTerm_eq hn hn3
  obtain rfl := readsTerm_eq hG hG1; obtain rfl := readsTerm_eq hG hG2; obtain rfl := readsTerm_eq hG hG3
  obtain rfl := readsTerm_eq hp hp1; obtain rfl := readsTerm_eq hp hp1'
  obtain rfl := readsTerm_eq hp hp2; obtain rfl := readsTerm_eq hp hp3
  obtain rfl := readsTerm_eq hh1 hh1'; obtain rfl := readsTerm_eq hh1 hh1''
  obtain rfl := readsTerm_eq hh2 hh2'; obtain rfl := readsTerm_eq hh2 hh2''
  refine hgoal (hC.mpr fun ΓL ρ hsc => ?_)
  obtain ⟨ep, ep', eS, hpe, hpe', hSe, hdp⟩ := hP1.mp hs1 ΓL ρ hsc
  cases EvalExpr.unique hpe hpe'
  rw [hdu0] at hSe; obtain rfl := evalExpr_inv_univ hSe; rw [hd0] at hdp
  obtain ⟨eh1, eh1', ep2, hh1e, hh1e', hpe2, hdh1⟩ := hP2.mp hs2 ΓL ρ hsc
  cases EvalExpr.unique hh1e hh1e'; cases EvalExpr.unique hpe hpe2
  obtain ⟨eh2, eh2', ep3, hh2e, hh2e', hpe3, hdh2⟩ := hP3.mp hs3 ΓL ρ hsc
  cases EvalExpr.unique hh2e hh2e'; cases EvalExpr.unique hpe hpe3
  exact ⟨eh1, eh2, ep, hh1e, hh2e, hpe, .proofIrrel hdp hdh1 hdh2⟩

theorem ax_73_extra (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 73 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, _, hl', hr', hT', hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hr4, hs4⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, hr5, hs5⟩ := hps ⟨4, by decide⟩
  obtain ⟨_, _, _, _, _, hw1, hk1, hl1, hr1', hT1, hP1⟩ := reads_equation σ' E eqs hr1
  obtain ⟨_, _, tls2, _, hn2, hk2, hls2, hls2', hP2⟩ := reads_sameLevels σ' E eqs hr2
  obtain ⟨_, _, _, hls3, hl3, hl3', hP3⟩ := reads_instExpr σ' E eqs hr3
  obtain ⟨_, _, _, hls4, hr4', hr4'', hP4⟩ := reads_instExpr σ' E eqs hr4
  obtain ⟨_, _, _, hls5, hT5, hT5', hP5⟩ := reads_instExpr σ' E eqs hr5
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hn hn2; obtain rfl := readsTerm_eq hk1 hk2
  obtain rfl := readsTerm_eq hls2 hls2'; obtain rfl := readsTerm_eq hls2 hls3
  obtain rfl := readsTerm_eq hls2 hls4; obtain rfl := readsTerm_eq hls2 hls5
  obtain rfl := readsTerm_eq hl1 hl3; obtain rfl := readsTerm_eq hl' hl3'
  obtain rfl := readsTerm_eq hr1' hr4'; obtain rfl := readsTerm_eq hr' hr4''
  obtain rfl := readsTerm_eq hT1 hT5; obtain rfl := readsTerm_eq hT' hT5'
  obtain ⟨ea, eb, eT, _, _, _, hlev, hrev, hTev, hcase⟩ := hP1.mp hs1
  obtain ⟨hlx, _, hwx, _, _⟩ := hP2.mp hs2
  refine hgoal (hC.mpr fun ΓL ρ _ => ?_)
  rcases hcase with
    ⟨c, ci, hconst, hallow, huv, hval, rfl, htyEq, htwf, hvwf⟩ |
    ⟨df, hdf, hallow, huv, rfl, rfl, rfl, hlwf, hrwf, htwf⟩
  · have hlsLen : (denLevels (instF σ' tls2)).length = ci.uvars := hlx.trans huv.symm
    have hinstParams : (Spec.Expr.const c (VLevel.params ci.uvars)).instL (denLevels (instF σ' tls2)) =
        .const c (denLevels (instF σ' tls2)) := by
      simp only [Spec.Expr.instL]
      congr 1
      refine List.ext_getElem (by simp [VLevel.params, hlsLen]) fun idx h1 h2 => ?_
      simp [VLevel.params, VLevel.inst, List.getD, h2]
    have hlev' := hP3.mp hs3 ρ _ (hlev ρ)
    rw [hinstParams] at hlev'
    subst htyEq
    exact ⟨.const c _, eb.instL _, ci.type.instL _,
      hlev', hP4.mp hs4 ρ eb (hrev ρ), hP5.mp hs5 ρ ci.type (hTev ρ),
      .delta hconst hallow hval htwf hvwf hwx hlsLen⟩
  · exact ⟨df.lhs.instL _, df.rhs.instL _, df.type.instL _,
      hP3.mp hs3 ρ df.lhs (hlev ρ), hP4.mp hs4 ρ df.rhs (hrev ρ), hP5.mp hs5 ρ df.type (hTev ρ),
      .extra hdf hallow hlwf hrwf htwf hwx (hlx.trans huv.symm)⟩

/-! ## Section 6: Group 5 — Alpha-Conversion Rules (`74..81`, 8 axioms) and `all_axioms_sound` -/

theorem ax_74_alphaRefl (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 74 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, _, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hb, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain rfl := readsTerm_eq ha hb
  exact hgoal (hC.mpr rfl)

theorem ax_75_alphaTrans (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 75 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, ha, hc, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, ha1, hb1, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, hb2, hc2, hP2⟩ := reads_alpha σ' E eqs hr2
  obtain rfl := readsTerm_eq ha ha1; obtain rfl := readsTerm_eq hb1 hb2; obtain rfl := readsTerm_eq hc hc2
  exact hgoal (hC.mpr ((hP1.mp hs1).trans (hP2.mp hs2)))

theorem ax_76_alphaApp (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 76 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hfa, hgb, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, _, hf, ha, hd1⟩ := reads_app σ' hfa; obtain ⟨_, _, hg, hb, hd2⟩ := reads_app σ' hgb
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hf1, hg1, hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, ha2, hb2, hP2⟩ := reads_alpha σ' E eqs hr2
  obtain rfl := readsTerm_eq hf hf1; obtain rfl := readsTerm_eq hg hg1
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq hb hb2
  exact hgoal (hC.mpr (hd1.trans ((congrArg₂ mkFApp (hP1.mp hs1) (hP2.mp hs2)).trans hd2.symm)))

theorem ax_77_alphaLamCong (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 77 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hl1, hl2, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_lam σ' hl1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_lam σ' hl2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hA1', hA2', hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, hb1_0, hb2_0, hP2⟩ := reads_alpha σ' E eqs hr2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA2 hA2'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨hno1, hop1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 3]; rfl) hx hb1_0 hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hx hb2_0 hb2
  have hbeq := rename_openAt_inj hno1 hno2 (hop1.trans ((hP2.mp hs2).trans hop2.symm))
  exact hgoal (hC.mpr (hd1.trans ((congrArg₂ mkFLam (hP1.mp hs1) hbeq).trans hd2.symm)))

theorem ax_78_alphaPiCong (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 78 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hp1, hp2, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, _, hA1, hb1, hd1⟩ := reads_pi σ' hp1; obtain ⟨_, _, hA2, hb2, hd2⟩ := reads_pi σ' hp2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, _, hA1', hA2', hP1⟩ := reads_alpha σ' E eqs hr1
  obtain ⟨_, _, hb1_0, hb2_0, hP2⟩ := reads_alpha σ' E eqs hr2
  obtain rfl := readsTerm_eq hA1 hA1'; obtain rfl := readsTerm_eq hA2 hA2'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨hno1, hop1, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 3]; rfl) hx hb1_0 hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hx hb2_0 hb2
  have hbeq := rename_openAt_inj hno1 hno2 (hop1.trans ((hP2.mp hs2).trans hop2.symm))
  exact hgoal (hC.mpr (hd1.trans ((congrArg₂ mkFPi (hP1.mp hs1) hbeq).trans hd2.symm)))

theorem ax_79_alphaLamRename (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 79 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hl1, hl2, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, tb1, hA1, hb1, hd1⟩ := reads_lam σ' hl1; obtain ⟨_, tb2, hA2, hb2, hd2⟩ := reads_lam σ' hl2
  obtain rfl := readsTerm_eq hA1 hA2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hy1, hb1', hb2_0, hP1⟩ := reads_subst σ' E eqs hr1
  obtain rfl := readsTerm_eq hb1 hb1'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨y, hy, hvarY⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 1)) (by rw [ax_arg_eq hax 1]; rfl) hy1
  have hno1 := rvar_depth1_fresh_other hre σ' (by rw [ax_arg_eq hax 3]; rfl)
    (by decide) (ax_bound_mem hax (u := 1)) (by decide) hx hy hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hy hb2_0 hb2
  have hopEq : rename (S := FSig T) (openAt y) (instF σ' tb1) = rename (S := FSig T) (openAt y) (instF σ' tb2) :=
    (subst0_var_eq_openAt y _).symm.trans ((congrArg (fun t => subst0 t _) hvarY.symm).trans
      ((hP1.mp hs1).symm.trans hop2.symm))
  have hbeq := rename_openAt_inj hno1 hno2 hopEq
  exact hgoal (hC.mpr (hd1.trans ((congrArg (mkFLam _) hbeq).trans hd2.symm)))

theorem ax_80_alphaPiRename (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 80 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, hre, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, hp1, hp2, hC⟩ := reads_alpha σ' E eqs hreadC
  obtain ⟨_, tb1, hA1, hb1, hd1⟩ := reads_pi σ' hp1; obtain ⟨_, tb2, hA2, hb2, hd2⟩ := reads_pi σ' hp2
  obtain rfl := readsTerm_eq hA1 hA2
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩
  obtain ⟨_, _, _, hy1, hb1', hb2_0, hP1⟩ := reads_subst σ' E eqs hr1
  obtain rfl := readsTerm_eq hb1 hb1'
  obtain ⟨x, hx⟩ := bound_lookup_expr assign (ax_bound_mem hax (u := 0)) (by rw [ax_arg_eq hax 0]; rfl)
  obtain ⟨y, hy, hvarY⟩ := bvar_depth0_inst σ' (ax_bound_mem hax (u := 1)) (by rw [ax_arg_eq hax 1]; rfl) hy1
  have hno1 := rvar_depth1_fresh_other hre σ' (by rw [ax_arg_eq hax 3]; rfl)
    (by decide) (ax_bound_mem hax (u := 1)) (by decide) hx hy hb1
  obtain ⟨hno2, hop2, _, _⟩ := rvar_depth1_link hre σ' (by rw [ax_arg_eq hax 4]; rfl) hy hb2_0 hb2
  have hopEq : rename (S := FSig T) (openAt y) (instF σ' tb1) = rename (S := FSig T) (openAt y) (instF σ' tb2) :=
    (subst0_var_eq_openAt y _).symm.trans ((congrArg (fun t => subst0 t _) hvarY.symm).trans
      ((hP1.mp hs1).symm.trans hop2.symm))
  have hbeq := rename_openAt_inj hno1 hno2 hopEq
  exact hgoal (hC.mpr (hd1.trans ((congrArg (mkFPi _) hbeq).trans hd2.symm)))

theorem ax_81_eqAlpha (E : Spec.Env) (eqs : Spec.Equation → Prop) : AxiomSoundAt T E eqs 81 := by
  intro ax hax Γ _ assign hHead ok σ hprems
  obtain ⟨_, _, σ', _, hreadC, hps, hgoal⟩ := unpackAxId hax ok σ hprems
  obtain ⟨_, _, _, _, _, _, hw, hn, hG, ha', hb', hA', hC⟩ := reads_eq σ' E eqs hreadC
  obtain ⟨_, hr1, hs1⟩ := hps ⟨0, by decide⟩; obtain ⟨_, hr2, hs2⟩ := hps ⟨1, by decide⟩
  obtain ⟨_, hr3, hs3⟩ := hps ⟨2, by decide⟩; obtain ⟨_, hr4, hs4⟩ := hps ⟨3, by decide⟩
  obtain ⟨_, _, _, _, _, _, hw1, hn1, hG1, ha, hb, hA, hP1⟩ := reads_eq σ' E eqs hr1
  obtain ⟨_, _, ha2, ha2', hP2⟩ := reads_alpha σ' E eqs hr2
  obtain ⟨_, _, hb3, hb3', hP3⟩ := reads_alpha σ' E eqs hr3
  obtain ⟨_, _, hA4, hA4', hP4⟩ := reads_alpha σ' E eqs hr4
  obtain rfl := readsTerm_eq hw hw1; obtain rfl := readsTerm_eq hn hn1; obtain rfl := readsTerm_eq hG hG1
  obtain rfl := readsTerm_eq ha ha2; obtain rfl := readsTerm_eq ha' ha2'
  obtain rfl := readsTerm_eq hb hb3; obtain rfl := readsTerm_eq hb' hb3'
  obtain rfl := readsTerm_eq hA hA4; obtain rfl := readsTerm_eq hA' hA4'
  have h1 := hP1.mp hs1
  rw [hP2.mp hs2, hP3.mp hs3, hP4.mp hs4] at h1
  exact hgoal (hC.mpr h1)

end CoreAxiomProofs

end ExtCoreAxioms
end Mettapedia.Languages.MM0.LeanLogic.LeanProjAxiomSoundness
