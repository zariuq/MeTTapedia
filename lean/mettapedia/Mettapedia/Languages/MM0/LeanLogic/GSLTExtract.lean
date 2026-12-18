module

public import Mettapedia.Languages.MM0.GSLTAlphaExtract
public import Mettapedia.Languages.MM0.LeanLogic.BinderConversion
public import Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge

/-!
# Constructive GSLT-to-MM0 Checked Proof Extractor on `core.mm0 + alpha.mm0`

Constructive (`Type`-valued, computable) proof-witness extractor from closed `DerivFrom`
trees in `withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ` to checked
`Kernel.ProofWitness` trees accepted by `Kernel.ProofWitness.check` against the
byte-certified `SpecTables.leanAlphaTheory` table.

All checked axiom applications are derived directly from `SpecTables.leanAlphaTheory`
through one generic lemma (`fireTableAxiom`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.GSLTExtract

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub sameVar)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator
  instantiate instantiateArgs Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.GSLT.Compilation.Correctness.TelescopeMaps (DerivFrom)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.GSLTAlphaExtract
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open Mettapedia.Languages.MM0.LeanLogic.GSLTControls
open Mettapedia.Languages.MM0.LeanLogic.WorldHypBridge

/-! ## Section 1: Checked witness container and table-derived axiom firing -/

/-- A constructive checked MM0 proof witness under `k` added `expr` dummies. -/
abbrev CheckedW (ctx : Context) (hyps : List Preterm) (e : Preterm) : Type :=
  Σ (k : Nat) (pf : ProofWitness), PLift (LChecks (extCtx ctx k) hyps pf e)

theorem extCtx_lchecks_mono {ctx : Context} {hyps : List Preterm} {k₁ k₂ : Nat}
    {pf : ProofWitness} {e : Preterm} (hle : k₁ ≤ k₂)
    (h : LChecks (extCtx ctx k₁) hyps pf e) :
    LChecks (extCtx ctx k₂) hyps pf e := by
  have hEq : extCtx ctx k₁ ++ List.replicate (k₂ - k₁) (.bound exprSortIdx) = extCtx ctx k₂ := by
    simp only [extCtx, List.append_assoc, ← List.replicate_add]
    congr 2; omega
  rw [← hEq]
  exact h.weakenContext _

theorem extCtx_lchecksList_mono {ctx : Context} {hyps : List Preterm} {k₁ k₂ : Nat}
    {ps : List ProofWitness} {es : List Preterm} (hle : k₁ ≤ k₂)
    (h : LChecksList (extCtx ctx k₁) hyps ps es) :
    LChecksList (extCtx ctx k₂) hyps ps es := by
  induction ps generalizing es with
  | nil => cases h; exact .nil
  | cons _ _ ih =>
      cases h with
      | cons hd tl => exact .cons (extCtx_lchecks_mono hle hd) (ih tl)

theorem CheckedW.check_eq_true {ctx : Context} {hyps : List Preterm} {e : Preterm}
    (w : CheckedW ctx hyps e) :
    ProofWitness.check leanAlphaTheory.termSignature (fun _ => none)
      leanAlphaTheory.theoremSignature (extCtx ctx w.1) hyps w.2.1 e = true :=
  (ProofWitness.check_iff _ _ _ _ _ _ _).mpr w.2.2.down

theorem CheckedW.toDerives {ctx : Context} {hyps : List Preterm} {e : Preterm}
    (w : CheckedW ctx hyps e) :
    LDerives (extCtx ctx w.1) hyps e :=
  w.2.2.down.derives

/-- Retrieve a concrete theorem declaration directly from the pinned `leanAlphaTheory` table. -/
def axDecl (idx : Nat) : TheoremDecl :=
  (leanAlphaTheory.theoremSignature idx).getD ⟨[], [], .term 0⟩

theorem theoremSignature_axDecl (idx : Nat)
    (h : (leanAlphaTheory.theoremSignature idx).isSome = true := by decide) :
    leanAlphaTheory.theoremSignature idx = some (axDecl idx) := by
  unfold axDecl
  cases hs : leanAlphaTheory.theoremSignature idx with
  | none => rw [hs] at h; cases h
  | some d => rfl

theorem eq_axDecl {idx : Nat} {decl : TheoremDecl}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl) :
    decl = axDecl idx := by
  unfold axDecl; rw [hsig]; rfl

/-- **Single generic checked axiom firing lemma** against the pinned `leanAlphaTheory` table.
Every checked axiom step in this module reduces directly to this lemma. -/
theorem fireTableAxiom {idx : Nat} {decl : TheoremDecl} {ctx : Context} {hyps : List Preterm}
    {args : List Preterm} {ps : List ProofWitness} {premConcls : List Preterm} {concl : Preterm}
    (hsig : leanAlphaTheory.theoremSignature idx = some decl)
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature decl.arguments ctx args)
    (hprems : Substitution.substituteList (Substitution.ofList args) decl.hypotheses = some premConcls)
    (hconcl : Preterm.substitute (Substitution.ofList args) decl.conclusion = some concl)
    (hps : LChecksList ctx hyps ps premConcls) :
    LChecks ctx hyps (.theoremApp idx args ps) concl :=
  .theoremApp (instantiation := ⟨premConcls, concl⟩) hsig
    ⟨hadm,
      (Substitution.substituteList_eq_some_iff _ _ _).mp hprems,
      (Preterm.substitute_eq_some_iff _ _ _).mp hconcl⟩
    hps

private theorem noBound_of_all {bs : Context}
    (h : bs.all (fun b => !isBoundBinder b) = true) :
    ∀ b ∈ bs, isBoundBinder b = false := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  simpa [Bool.not_eq_true'] using h1

private theorem forall_zip_nil {α β : Type} {P : α → β → Prop} :
    ∀ x y, (x, y) ∈ ([].zip ([] : List β) : List (α × β)) → P x y := by
  intro _ _ h; cases h

private theorem forall_zip_cons {α β : Type} {P : α → β → Prop}
    {a : α} {b : β} {as : List α} {bs : List β}
    (h1 : P a b) (h2 : ∀ x y, (x, y) ∈ as.zip bs → P x y) :
    ∀ x y, (x, y) ∈ (a :: as).zip (b :: bs) → P x y := by
  intro x y hmem
  rw [List.zip_cons_cons] at hmem
  rcases List.mem_cons.mp hmem with hEq | htl
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact h1
  · exact h2 x y htl

private theorem dv_skip_dep {x : Nat} {k : Nat} {s : Nat} {deps : Finset Nat} {e : Preterm}
    (hmem : k ∈ deps := by decide) :
    ∀ s' deps', Binder.regular s deps = Binder.regular s' deps' → k ∉ deps' → ¬ Preterm.Occurs x e := by
  intro _ _ hEq hnot
  cases hEq; exact absurd hmem hnot

private theorem dv_use {x k s : Nat} {deps : Finset Nat} {e : Preterm}
    (hno : ¬ Preterm.Occurs x e) :
    ∀ s' deps', Binder.regular s deps = Binder.regular s' deps' → k ∉ deps' → ¬ Preterm.Occurs x e := by
  intro _ _ _ _; exact hno

/-- Fire any zero-bound-variable axiom from `leanAlphaTheory` via `fireTableAxiom`. -/
theorem fireTableZeroBound (idx : Nat)
    {ctx : Context} {hyps : List Preterm} {args : List Preterm}
    {ps : List ProofWitness} {premConcls : List Preterm} {concl : Preterm}
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx)
      args (axDecl idx).arguments)
    (hprems : Substitution.substituteList (Substitution.ofList args) (axDecl idx).hypotheses = some premConcls)
    (hconcl : Preterm.substitute (Substitution.ofList args) (axDecl idx).conclusion = some concl)
    (hps : LChecksList ctx hyps ps premConcls)
    (h : (leanAlphaTheory.theoremSignature idx).isSome = true := by decide)
    (hnoBound : (axDecl idx).arguments.all (fun b => !isBoundBinder b) = true := by decide) :
    LChecks ctx hyps (.theoremApp idx args ps) concl :=
  fireTableAxiom (theoremSignature_axDecl idx h)
    (admissible_zero_bound (noBound_of_all hnoBound) hfits)
    hprems hconcl hps

/-- Fire any one-bound-variable axiom (slot 0 bound of sort `expr`) from `leanAlphaTheory`
via `fireTableAxiom`. -/
theorem fireTableOneBound (idx : Nat)
    {ctx : Context} (hg : GroundRegular ctx) {x : Nat}
    {hyps : List Preterm} {restArgs : List Preterm}
    {ps : List ProofWitness} {premConcls : List Preterm} {concl : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx)
      restArgs (axDecl idx).arguments.tail)
    (hdv : ∀ b e, (b, e) ∈ (axDecl idx).arguments.tail.zip restArgs →
      ∀ s deps, b = .regular s deps → 0 ∉ deps → ¬ Preterm.Occurs x e)
    (hprems : Substitution.substituteList (Substitution.ofList (.var x :: restArgs))
      (axDecl idx).hypotheses = some premConcls)
    (hconcl : Preterm.substitute (Substitution.ofList (.var x :: restArgs))
      (axDecl idx).conclusion = some concl)
    (hps : LChecksList ctx hyps ps premConcls)
    (h : (leanAlphaTheory.theoremSignature idx).isSome = true := by decide)
    (hbind : (axDecl idx).arguments = .bound exprSortIdx :: (axDecl idx).arguments.tail := by decide)
    (hnoBound : (axDecl idx).arguments.tail.all (fun b => !isBoundBinder b) = true := by decide) :
    LChecks ctx hyps (.theoremApp idx (.var x :: restArgs) ps) concl :=
  fireTableAxiom (theoremSignature_axDecl idx h)
    (hbind.symm ▸ admissible_one_bound hg hx (noBound_of_all hnoBound) hfits hdv)
    hprems hconcl hps

/-- Fire any two-bound-variable axiom (slots 0 and 1 bound of sort `expr`) from `leanAlphaTheory`
via `fireTableAxiom`. -/
theorem fireTableTwoBound (idx : Nat)
    {ctx : Context} (hg : GroundRegular ctx) {x y : Nat}
    {hyps : List Preterm} {restArgs : List Preterm}
    {ps : List ProofWitness} {premConcls : List Preterm} {concl : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hfits : List.Forall₂ (Preterm.FitsBinder leanAlphaTheory.termSignature ctx)
      restArgs (axDecl idx).arguments.tail.tail)
    (hdv0 : ∀ b e, (b, e) ∈ (axDecl idx).arguments.tail.tail.zip restArgs →
      ∀ s deps, b = .regular s deps → 0 ∉ deps → ¬ Preterm.Occurs x e)
    (hdv1 : ∀ b e, (b, e) ∈ (axDecl idx).arguments.tail.tail.zip restArgs →
      ∀ s deps, b = .regular s deps → 1 ∉ deps → ¬ Preterm.Occurs y e)
    (hprems : Substitution.substituteList (Substitution.ofList (.var x :: .var y :: restArgs))
      (axDecl idx).hypotheses = some premConcls)
    (hconcl : Preterm.substitute (Substitution.ofList (.var x :: .var y :: restArgs))
      (axDecl idx).conclusion = some concl)
    (hps : LChecksList ctx hyps ps premConcls)
    (h : (leanAlphaTheory.theoremSignature idx).isSome = true := by decide)
    (hbind : (axDecl idx).arguments =
      .bound exprSortIdx :: .bound exprSortIdx :: (axDecl idx).arguments.tail.tail := by decide)
    (hnoBound : (axDecl idx).arguments.tail.tail.all (fun b => !isBoundBinder b) = true := by decide) :
    LChecks ctx hyps (.theoremApp idx (.var x :: .var y :: restArgs) ps) concl :=
  fireTableAxiom (theoremSignature_axDecl idx h)
    (hbind.symm ▸ admissible_two_bound hg hx hy hne (noBound_of_all hnoBound) hfits hdv0 hdv1)
    hprems hconcl hps

/-! ### Thin checked axiom wrappers (all calling `fireTableAxiom` via `axDecl`) -/

theorem check_instVar {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hls : LHasType ctx ls levelsSortIdx) :
    LChecks ctx hyps (.theoremApp instVarAxIdx [.var x, ls] [])
      (mkInstExpr ls (.var x) (.var x)) :=
  fireTableOneBound instVarAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hls) .nil)
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hls hx)) forall_zip_nil)
    (hprems := rfl) (hconcl := rfl) .nil

theorem check_instSort {ctx : Context} {hyps : List Preterm} {ls a b : Preterm} {p : ProofWitness}
    (hls : LHasType ctx ls levelsSortIdx)
    (ha : LHasType ctx a levelSortIdx) (hb : LHasType ctx b levelSortIdx)
    (hp : LChecks ctx hyps p (mkInst ls a b)) :
    LChecks ctx hyps (.theoremApp instSortAxIdx [ls, a, b] [p])
      (mkInstExpr ls (mkUniv a) (mkUniv b)) :=
  fireTableZeroBound instSortAxIdx
    (hfits := .cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb) .nil)))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_instConst {ctx : Context} {hyps : List Preterm} {ls c xs ys : Preterm} {p : ProofWitness}
    (hls : LHasType ctx ls levelsSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hxs : LHasType ctx xs levelsSortIdx) (hys : LHasType ctx ys levelsSortIdx)
    (hp : LChecks ctx hyps p (mkInstList ls xs ys)) :
    LChecks ctx hyps (.theoremApp instConstAxIdx [ls, c, xs, ys] [p])
      (mkInstExpr ls (mkConst c xs) (mkConst c ys)) :=
  fireTableZeroBound instConstAxIdx
    (hfits := .cons (.regular hls) (.cons (.regular hc) (.cons (.regular hxs) (.cons (.regular hys) .nil))))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_instApp {ctx : Context} {hyps : List Preterm} {ls a b c d : Preterm}
    {p1 p2 : ProofWitness}
    (hls : LHasType ctx ls levelsSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkInstExpr ls a b))
    (hp2 : LChecks ctx hyps p2 (mkInstExpr ls c d)) :
    LChecks ctx hyps (.theoremApp instAppAxIdx [ls, a, b, c, d] [p1, p2])
      (mkInstExpr ls (mkApp a c) (mkApp b d)) :=
  fireTableZeroBound instAppAxIdx
    (hfits := .cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb)
      (.cons (.regular hc) (.cons (.regular hd) .nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_instLam {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls a b c d : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hls : LHasType ctx ls levelsSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b)
    (hp1 : LChecks ctx hyps p1 (mkInstExpr ls a b))
    (hp2 : LChecks ctx hyps p2 (mkInstExpr ls c d)) :
    LChecks ctx hyps (.theoremApp instLamAxIdx [.var x, ls, a, b, c, d] [p1, p2])
      (mkInstExpr ls (mkLam (.var x) a c) (mkLam (.var x) b d)) :=
  fireTableOneBound instLamAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb)
      (.cons (.regular hc) (.cons (.regular hd) .nil)))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hls hx))
      (forall_zip_cons (dv_use hna)
      (forall_zip_cons (dv_use hnb)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_instPi {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {ls a b c d : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hls : LHasType ctx ls levelsSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b)
    (hp1 : LChecks ctx hyps p1 (mkInstExpr ls a b))
    (hp2 : LChecks ctx hyps p2 (mkInstExpr ls c d)) :
    LChecks ctx hyps (.theoremApp instPiAxIdx [.var x, ls, a, b, c, d] [p1, p2])
      (mkInstExpr ls (mkPi (.var x) a c) (mkPi (.var x) b d)) :=
  fireTableOneBound instPiAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hls) (.cons (.regular ha) (.cons (.regular hb)
      (.cons (.regular hc) (.cons (.regular hd) .nil)))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hls hx))
      (forall_zip_cons (dv_use hna)
      (forall_zip_cons (dv_use hnb)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_substVar {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (ha : LHasType ctx a exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) :
    LChecks ctx hyps (.theoremApp substVarAxIdx [.var x, a] [])
      (mkSubst (.var x) a (.var x) a) :=
  fireTableOneBound substVarAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular ha) .nil)
    (hdv := forall_zip_cons (dv_use hnxa) forall_zip_nil)
    (hprems := rfl) (hconcl := rfl) .nil

theorem check_substFresh {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxb : ¬ Preterm.Occurs x b) :
    LChecks ctx hyps (.theoremApp substFreshAxIdx [.var x, a, b] [])
      (mkSubst (.var x) a b b) :=
  fireTableOneBound substFreshAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular ha) (.cons (.regular hb) .nil))
    (hdv := forall_zip_cons (dv_use hnxa) (forall_zip_cons (dv_use hnxb) forall_zip_nil))
    (hprems := rfl) (hconcl := rfl) .nil

theorem check_substApp {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {a f u f' u' : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (ha : LHasType ctx a exprSortIdx)
    (hf : LHasType ctx f exprSortIdx) (hu : LHasType ctx u exprSortIdx)
    (hf' : LHasType ctx f' exprSortIdx) (hu' : LHasType ctx u' exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxf' : ¬ Preterm.Occurs x f') (hnxu' : ¬ Preterm.Occurs x u')
    (hp1 : LChecks ctx hyps p1 (mkSubst (.var x) a f f'))
    (hp2 : LChecks ctx hyps p2 (mkSubst (.var x) a u u')) :
    LChecks ctx hyps (.theoremApp substAppAxIdx [.var x, a, f, u, f', u'] [p1, p2])
      (mkSubst (.var x) a (mkApp f u) (mkApp f' u')) :=
  fireTableOneBound substAppAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular ha) (.cons (.regular hf) (.cons (.regular hu)
      (.cons (.regular hf') (.cons (.regular hu') .nil)))))
    (hdv := forall_zip_cons (dv_use hnxa)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxf')
      (forall_zip_cons (dv_use hnxu') forall_zip_nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_substLam {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {a A A' b b' : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (ha : LHasType ctx a exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hA' : LHasType ctx A' exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxA' : ¬ Preterm.Occurs x A') (hnxb' : ¬ Preterm.Occurs x b')
    (hnya : ¬ Preterm.Occurs y a) (hnyA : ¬ Preterm.Occurs y A) (hnyA' : ¬ Preterm.Occurs y A')
    (hp1 : LChecks ctx hyps p1 (mkSubst (.var x) a A A'))
    (hp2 : LChecks ctx hyps p2 (mkSubst (.var x) a b b')) :
    LChecks ctx hyps (.theoremApp substLamAxIdx [.var x, .var y, a, A, A', b, b'] [p1, p2])
      (mkSubst (.var x) a (mkLam (.var y) A b) (mkLam (.var y) A' b')) :=
  fireTableTwoBound substLamAxIdx (hg := hg) (hx := hx) (hy := hy) (hne := hne)
    (hfits := .cons (.regular ha) (.cons (.regular hA) (.cons (.regular hA')
      (.cons (.regular hb) (.cons (.regular hb') .nil)))))
    (hdv0 := forall_zip_cons (dv_use hnxa)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxA')
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxb') forall_zip_nil)))))
    (hdv1 := forall_zip_cons (dv_use hnya)
      (forall_zip_cons (dv_use hnyA)
      (forall_zip_cons (dv_use hnyA')
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_substPi {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {a A A' b b' : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (ha : LHasType ctx a exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hA' : LHasType ctx A' exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hnxa : ¬ Preterm.Occurs x a) (hnxA' : ¬ Preterm.Occurs x A') (hnxb' : ¬ Preterm.Occurs x b')
    (hnya : ¬ Preterm.Occurs y a) (hnyA : ¬ Preterm.Occurs y A) (hnyA' : ¬ Preterm.Occurs y A')
    (hp1 : LChecks ctx hyps p1 (mkSubst (.var x) a A A'))
    (hp2 : LChecks ctx hyps p2 (mkSubst (.var x) a b b')) :
    LChecks ctx hyps (.theoremApp substPiAxIdx [.var x, .var y, a, A, A', b, b'] [p1, p2])
      (mkSubst (.var x) a (mkPi (.var y) A b) (mkPi (.var y) A' b')) :=
  fireTableTwoBound substPiAxIdx (hg := hg) (hx := hx) (hy := hy) (hne := hne)
    (hfits := .cons (.regular ha) (.cons (.regular hA) (.cons (.regular hA')
      (.cons (.regular hb) (.cons (.regular hb') .nil)))))
    (hdv0 := forall_zip_cons (dv_use hnxa)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxA')
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxb') forall_zip_nil)))))
    (hdv1 := forall_zip_cons (dv_use hnya)
      (forall_zip_cons (dv_use hnyA)
      (forall_zip_cons (dv_use hnyA')
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_alphaRefl {ctx : Context} {hyps : List Preterm} {a : Preterm}
    (ha : LHasType ctx a exprSortIdx) :
    LChecks ctx hyps (.theoremApp alphaReflAxIdx [a] []) (mkAlpha a a) :=
  fireTableZeroBound alphaReflAxIdx (hfits := .cons (.regular ha) .nil)
    (hprems := rfl) (hconcl := rfl) .nil

theorem check_alphaTrans {ctx : Context} {hyps : List Preterm} {a b c : Preterm}
    {p1 p2 : ProofWitness}
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkAlpha a b))
    (hp2 : LChecks ctx hyps p2 (mkAlpha b c)) :
    LChecks ctx hyps (.theoremApp alphaTransAxIdx [a, b, c] [p1, p2]) (mkAlpha a c) :=
  fireTableZeroBound alphaTransAxIdx
    (hfits := .cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) .nil)))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_alphaApp {ctx : Context} {hyps : List Preterm} {f g a b : Preterm}
    {p1 p2 : ProofWitness}
    (hf : LHasType ctx f exprSortIdx) (hg' : LHasType ctx g exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkAlpha f g))
    (hp2 : LChecks ctx hyps p2 (mkAlpha a b)) :
    LChecks ctx hyps (.theoremApp alphaAppAxIdx [f, g, a, b] [p1, p2])
      (mkAlpha (mkApp f a) (mkApp g b)) :=
  fireTableZeroBound alphaAppAxIdx
    (hfits := .cons (.regular hf) (.cons (.regular hg') (.cons (.regular ha) (.cons (.regular hb) .nil))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_alphaLamCong {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {A B b d : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkAlpha A B))
    (hp2 : LChecks ctx hyps p2 (mkAlpha b d)) :
    LChecks ctx hyps (.theoremApp alphaLamCongAxIdx [.var x, A, B, b, d] [p1, p2])
      (mkAlpha (mkLam (.var x) A b) (mkLam (.var x) B d)) :=
  fireTableOneBound alphaLamCongAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hA) (.cons (.regular hB) (.cons (.regular hb) (.cons (.regular hd) .nil))))
    (hdv := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_alphaPiCong {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {A B b d : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkAlpha A B))
    (hp2 : LChecks ctx hyps p2 (mkAlpha b d)) :
    LChecks ctx hyps (.theoremApp alphaPiCongAxIdx [.var x, A, B, b, d] [p1, p2])
      (mkAlpha (mkPi (.var x) A b) (mkPi (.var x) B d)) :=
  fireTableOneBound alphaPiCongAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hA) (.cons (.regular hB) (.cons (.regular hb) (.cons (.regular hd) .nil))))
    (hdv := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_alphaLamRename {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {A b b' : Preterm} {p : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hnyb : ¬ Preterm.Occurs y b) (hnxb' : ¬ Preterm.Occurs x b')
    (hp : LChecks ctx hyps p (mkSubst (.var x) (.var y) b b')) :
    LChecks ctx hyps (.theoremApp alphaLamRenameAxIdx [.var x, .var y, A, b, b'] [p])
      (mkAlpha (mkLam (.var x) A b) (mkLam (.var y) A b')) :=
  fireTableTwoBound alphaLamRenameAxIdx (hg := hg) (hx := hx) (hy := hy) (hne := hne)
    (hfits := .cons (.regular hA) (.cons (.regular hb) (.cons (.regular hb') .nil)))
    (hdv0 := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxb') forall_zip_nil)))
    (hdv1 := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnyb)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_alphaPiRename {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {A b b' : Preterm} {p : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hA : LHasType ctx A exprSortIdx) (hb : LHasType ctx b exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hnyb : ¬ Preterm.Occurs y b) (hnxb' : ¬ Preterm.Occurs x b')
    (hp : LChecks ctx hyps p (mkSubst (.var x) (.var y) b b')) :
    LChecks ctx hyps (.theoremApp alphaPiRenameAxIdx [.var x, .var y, A, b, b'] [p])
      (mkAlpha (mkPi (.var x) A b) (mkPi (.var y) A b')) :=
  fireTableTwoBound alphaPiRenameAxIdx (hg := hg) (hx := hx) (hy := hy) (hne := hne)
    (hfits := .cons (.regular hA) (.cons (.regular hb) (.cons (.regular hb') .nil)))
    (hdv0 := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnxb') forall_zip_nil)))
    (hdv1 := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnyb)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_eqAlpha {ctx : Context} {hyps : List Preterm}
    {E n G a b a' b' A A' : Preterm} {pe pa pb pA : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (ha' : LHasType ctx a' exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hA' : LHasType ctx A' exprSortIdx)
    (hpe : LChecks ctx hyps pe (mkEq E n G a b A))
    (hpa : LChecks ctx hyps pa (mkAlpha a a'))
    (hpb : LChecks ctx hyps pb (mkAlpha b b'))
    (hpA : LChecks ctx hyps pA (mkAlpha A A')) :
    LChecks ctx hyps (.theoremApp eqAlphaAxIdx [E, n, G, a, b, a', b', A, A'] [pe, pa, pb, pA])
      (mkEq E n G a' b' A') :=
  fireTableZeroBound eqAlphaAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular ha')
      (.cons (.regular hb') (.cons (.regular hA) (.cons (.regular hA') .nil)))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hpe (.cons hpa (.cons hpb (.cons hpA .nil))))

/-- Compact `alphaTrans` that skips trivial reflexivity links (`a == b` or `b == c`). -/
def smartAlphaTrans (a b c : Preterm) (p q : ProofWitness) : ProofWitness :=
  if a == b then q else if b == c then p else .theoremApp alphaTransAxIdx [a, b, c] [p, q]

theorem check_smartAlphaTrans {ctx : Context} {hyps : List Preterm}
    {a b c : Preterm} {p q : ProofWitness}
    (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx)
    (hp : LChecks ctx hyps p (mkAlpha a b))
    (hq : LChecks ctx hyps q (mkAlpha b c)) :
    LChecks ctx hyps (smartAlphaTrans a b c p q) (mkAlpha a c) := by
  unfold smartAlphaTrans
  by_cases h1 : (a == b) = true
  · have heq : a = b := beq_iff_eq.mp h1
    simp only [h1, ↓reduceIte]; rwa [heq]
  · by_cases h2 : (b == c) = true
    · have heq : b = c := beq_iff_eq.mp h2
      simp only [h1, h2, ↓reduceIte]; rwa [← heq]
    · simp only [h1, h2]
      exact check_alphaTrans ha hb hc hp hq

/-- Compact `eqAlpha` that skips the step whenever endpoints and types are already equal. -/
def smartEqAlpha (E n G a b a' b' A A' : Preterm)
    (pEq pA pB pT : ProofWitness) : ProofWitness :=
  if a == a' && b == b' && A == A' then pEq
  else .theoremApp eqAlphaAxIdx [E, n, G, a, b, a', b', A, A'] [pEq, pA, pB, pT]

theorem check_smartEqAlpha {ctx : Context} {hyps : List Preterm}
    {E n G a b a' b' A A' : Preterm} {pEq pA pB pT : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (ha' : LHasType ctx a' exprSortIdx) (hb' : LHasType ctx b' exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hA' : LHasType ctx A' exprSortIdx)
    (hpEq : LChecks ctx hyps pEq (mkEq E n G a b A))
    (hpA : LChecks ctx hyps pA (mkAlpha a a'))
    (hpB : LChecks ctx hyps pB (mkAlpha b b'))
    (hpT : LChecks ctx hyps pT (mkAlpha A A')) :
    LChecks ctx hyps (smartEqAlpha E n G a b a' b' A A' pEq pA pB pT)
      (mkEq E n G a' b' A') := by
  unfold smartEqAlpha
  by_cases h : (a == a' && b == b' && A == A') = true
  · simp only [h, ↓reduceIte]
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨⟨rfl, rfl⟩, rfl⟩
    exact hpEq
  · simp only [h]
    exact check_eqAlpha hE hn hG ha hb ha' hb' hA hA' hpEq hpA hpB hpT

theorem check_here {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x : Nat} {G A : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) :
    LChecks ctx hyps (.theoremApp hereAxIdx [.var x, G, A] [])
      (mkLookup (mkPush G (.var x) A) (.var x) A) :=
  fireTableOneBound hereAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hG) (.cons (.regular hA) .nil))
    (hdv := forall_zip_cons (dv_use hnG) (forall_zip_cons (dv_use hnA) forall_zip_nil))
    (hprems := rfl) (hconcl := rfl) .nil

theorem check_there {ctx : Context} {hyps : List Preterm} (hg : GroundRegular ctx)
    {x y : Nat} {G A B : Preterm} {p : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hy : ctx[y]? = some (.bound exprSortIdx))
    (hne : x ≠ y)
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hnG : ¬ Preterm.Occurs y G) (hnA : ¬ Preterm.Occurs y A) (hnB : ¬ Preterm.Occurs y B)
    (hp : LChecks ctx hyps p (mkLookup G (.var x) A)) :
    LChecks ctx hyps (.theoremApp thereAxIdx [.var x, .var y, G, A, B] [p])
      (mkLookup (mkPush G (.var y) B) (.var x) A) :=
  fireTableTwoBound thereAxIdx (hg := hg) (hx := hx) (hy := hy) (hne := hne)
    (hfits := .cons (.regular hG) (.cons (.regular hA) (.cons (.regular hB) .nil)))
    (hdv0 := forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil)))
    (hdv1 := forall_zip_cons (dv_use hnG)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_use hnB) forall_zip_nil)))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_var {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A : Preterm} {p : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hp : LChecks ctx hyps p (mkLookup G (.var x) A)) :
    LChecks ctx hyps (.theoremApp varAxIdx [.var x, E, n, G, A] [p])
      (mkEq E n G (.var x) (.var x) A) :=
  fireTableOneBound varAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG) (.cons (.regular hA) .nil))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil))))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_symm {ctx : Context} {hyps : List Preterm} {E n G a b A : Preterm} {p : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (hp : LChecks ctx hyps p (mkEq E n G a b A)) :
    LChecks ctx hyps (.theoremApp symmAxIdx [E, n, G, a, b, A] [p]) (mkEq E n G b a A) :=
  fireTableZeroBound symmAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hA) .nil))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_trans {ctx : Context} {hyps : List Preterm} {E n G a b c A : Preterm}
    {p1 p2 : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hc : LHasType ctx c exprSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G a b A))
    (hp2 : LChecks ctx hyps p2 (mkEq E n G b c A)) :
    LChecks ctx hyps (.theoremApp transAxIdx [E, n, G, a, b, c, A] [p1, p2]) (mkEq E n G a c A) :=
  fireTableZeroBound transAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular ha) (.cons (.regular hb) (.cons (.regular hc) (.cons (.regular hA) .nil)))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_sortEq {ctx : Context} {hyps : List Preterm} {E n G u v : Preterm} {p : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hu : LHasType ctx u levelSortIdx) (hv : LHasType ctx v levelSortIdx)
    (hp : LChecks ctx hyps p (mkEquiv n u v)) :
    LChecks ctx hyps (.theoremApp sortEqAxIdx [E, n, G, u, v] [p])
      (mkEq E n G (mkUniv u) (mkUniv v) (mkUniv (mkSucc u))) :=
  fireTableZeroBound sortEqAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hu) (.cons (.regular hv) .nil)))))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_constEq {ctx : Context} {hyps : List Preterm}
    {E n G c k A B ls1 ls2 : Preterm} {p1 p2 p3 : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hk : LHasType ctx k numSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hB : LHasType ctx B exprSortIdx)
    (hls1 : LHasType ctx ls1 levelsSortIdx) (hls2 : LHasType ctx ls2 levelsSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkHas E c k A))
    (hp2 : LChecks ctx hyps p2 (mkSameLevels n k ls1 ls2))
    (hp3 : LChecks ctx hyps p3 (mkInstExpr ls1 A B)) :
    LChecks ctx hyps (.theoremApp constEqAxIdx [E, n, G, c, k, A, B, ls1, ls2] [p1, p2, p3])
      (mkEq E n G (mkConst c ls1) (mkConst c ls2) B) :=
  fireTableZeroBound constEqAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hc) (.cons (.regular hk) (.cons (.regular hA)
      (.cons (.regular hB) (.cons (.regular hls1) (.cons (.regular hls2) .nil)))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 (.cons hp3 .nil)))

theorem check_appEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G f g a b A B R : Preterm} {p1 p2 p3 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hf : LHasType ctx f exprSortIdx) (hg' : LHasType ctx g exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hR : LHasType ctx R exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hna : ¬ Preterm.Occurs x a) (hnb : ¬ Preterm.Occurs x b)
    (hnA : ¬ Preterm.Occurs x A) (hnR : ¬ Preterm.Occurs x R)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G f g (mkPi (.var x) A B)))
    (hp2 : LChecks ctx hyps p2 (mkEq E n G a b A))
    (hp3 : LChecks ctx hyps p3 (mkSubst (.var x) a B R)) :
    LChecks ctx hyps (.theoremApp appEqAxIdx [.var x, E, n, G, f, g, a, b, A, B, R] [p1, p2, p3])
      (mkEq E n G (mkApp f a) (mkApp g b) R) :=
  fireTableOneBound appEqAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hf) (.cons (.regular hg') (.cons (.regular ha)
      (.cons (.regular hb) (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular hR) .nil))))))))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_use hnG)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hna)
      (forall_zip_cons (dv_use hnb)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnR) forall_zip_nil))))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 (.cons hp3 .nil)))

theorem check_lamEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A C b d B u : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hC : LHasType ctx C exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hB : LHasType ctx B exprSortIdx) (hu : LHasType ctx u levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G A C (mkUniv u)))
    (hp2 : LChecks ctx hyps p2 (mkEq E n (mkPush G (.var x) A) b d B)) :
    LChecks ctx hyps (.theoremApp lamEqAxIdx [.var x, E, n, G, A, C, b, d, B, u] [p1, p2])
      (mkEq E n G (mkLam (.var x) A b) (mkLam (.var x) C d) (mkPi (.var x) A B)) :=
  fireTableOneBound lamEqAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hA) (.cons (.regular hC) (.cons (.regular hb)
      (.cons (.regular hd) (.cons (.regular hB) (.cons (.regular hu) .nil)))))))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_use hnG)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_use hnC)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hu hx)) forall_zip_nil)))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_piEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A C b d u v : Preterm} {p1 p2 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hC : LHasType ctx C exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hd : LHasType ctx d exprSortIdx)
    (hu : LHasType ctx u levelSortIdx) (hv : LHasType ctx v levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G A C (mkUniv u)))
    (hp2 : LChecks ctx hyps p2 (mkEq E n (mkPush G (.var x) A) b d (mkUniv v))) :
    LChecks ctx hyps (.theoremApp piEqAxIdx [.var x, E, n, G, A, C, b, d, u, v] [p1, p2])
      (mkEq E n G (mkPi (.var x) A b) (mkPi (.var x) C d) (mkUniv (mkImax u v))) :=
  fireTableOneBound piEqAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hA) (.cons (.regular hC) (.cons (.regular hb)
      (.cons (.regular hd) (.cons (.regular hu) (.cons (.regular hv) .nil)))))))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_use hnG)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_use hnC)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hu hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hv hx)) forall_zip_nil)))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_conv {ctx : Context} {hyps : List Preterm} {E n G A B a b u : Preterm}
    {p1 p2 : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hu : LHasType ctx u levelSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G A B (mkUniv u)))
    (hp2 : LChecks ctx hyps p2 (mkEq E n G a b A)) :
    LChecks ctx hyps (.theoremApp convAxIdx [E, n, G, A, B, a, b, u] [p1, p2])
      (mkEq E n G a b B) :=
  fireTableZeroBound convAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hA) (.cons (.regular hB) (.cons (.regular ha)
      (.cons (.regular hb) (.cons (.regular hu) .nil))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 .nil))

theorem check_beta {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A a b B r T : Preterm} {p1 p2 p3 p4 : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (ha : LHasType ctx a exprSortIdx)
    (hb : LHasType ctx b exprSortIdx) (hB : LHasType ctx B exprSortIdx)
    (hr : LHasType ctx r exprSortIdx) (hT : LHasType ctx T exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hna : ¬ Preterm.Occurs x a)
    (hnr : ¬ Preterm.Occurs x r) (hnT : ¬ Preterm.Occurs x T)
    (hp1 : LChecks ctx hyps p1 (mkEq E n (mkPush G (.var x) A) b b B))
    (hp2 : LChecks ctx hyps p2 (mkEq E n G a a A))
    (hp3 : LChecks ctx hyps p3 (mkSubst (.var x) a b r))
    (hp4 : LChecks ctx hyps p4 (mkSubst (.var x) a B T)) :
    LChecks ctx hyps (.theoremApp betaAxIdx [.var x, E, n, G, A, a, b, B, r, T] [p1, p2, p3, p4])
      (mkEq E n G (mkApp (mkLam (.var x) A b) a) r T) :=
  fireTableOneBound betaAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hA) (.cons (.regular ha) (.cons (.regular hb)
      (.cons (.regular hB) (.cons (.regular hr) (.cons (.regular hT) .nil)))))))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_use hnG)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_use hna)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnr)
      (forall_zip_cons (dv_use hnT) forall_zip_nil)))))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 (.cons hp3 (.cons hp4 .nil))))

theorem check_eta {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {E n G A f B : Preterm} {p : ProofWitness}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hA : LHasType ctx A exprSortIdx) (hf : LHasType ctx f exprSortIdx)
    (hB : LHasType ctx B exprSortIdx)
    (hnA : ¬ Preterm.Occurs x A) (hnf : ¬ Preterm.Occurs x f)
    (hp : LChecks ctx hyps p (mkEq E n G f f (mkPi (.var x) A B))) :
    LChecks ctx hyps (.theoremApp etaAxIdx [.var x, E, n, G, A, f, B] [p])
      (mkEq E n G (mkLam (.var x) A (mkApp f (.var x))) f (mkPi (.var x) A B)) :=
  fireTableOneBound etaAxIdx (hg := hg) (hx := hx)
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hA) (.cons (.regular hf) (.cons (.regular hB) .nil))))))
    (hdv := forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hE hx))
      (forall_zip_cons (dv_use (atomic_not_occurs_bound hwf (by decide) hn hx))
      (forall_zip_cons (dv_skip_dep)
      (forall_zip_cons (dv_use hnA)
      (forall_zip_cons (dv_use hnf)
      (forall_zip_cons (dv_skip_dep) forall_zip_nil))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp .nil)

theorem check_proofIrrel {ctx : Context} {hyps : List Preterm} {E n G p h kE : Preterm}
    {p1 p2 p3 : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (hp : LHasType ctx p exprSortIdx) (hh : LHasType ctx h exprSortIdx)
    (hkE : LHasType ctx kE exprSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkEq E n G p p (mkUniv (.term baseTermIdx))))
    (hp2 : LChecks ctx hyps p2 (mkEq E n G h h p))
    (hp3 : LChecks ctx hyps p3 (mkEq E n G kE kE p)) :
    LChecks ctx hyps (.theoremApp proofIrrelAxIdx [E, n, G, p, h, kE] [p1, p2, p3])
      (mkEq E n G h kE p) :=
  fireTableZeroBound proofIrrelAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hp) (.cons (.regular hh) (.cons (.regular hkE) .nil))))))
    (hprems := rfl) (hconcl := rfl) (.cons hp1 (.cons hp2 (.cons hp3 .nil)))

theorem check_extra {ctx : Context} {hyps : List Preterm}
    {E n G k a b T l r A ls : Preterm} {p1 p2 p3 p4 p5 : ProofWitness}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx) (hk : LHasType ctx k numSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hT : LHasType ctx T exprSortIdx) (hl : LHasType ctx l exprSortIdx)
    (hr : LHasType ctx r exprSortIdx) (hA : LHasType ctx A exprSortIdx)
    (hls : LHasType ctx ls levelsSortIdx)
    (hp1 : LChecks ctx hyps p1 (mkEquation E k a b T))
    (hp2 : LChecks ctx hyps p2 (mkSameLevels n k ls ls))
    (hp3 : LChecks ctx hyps p3 (mkInstExpr ls a l))
    (hp4 : LChecks ctx hyps p4 (mkInstExpr ls b r))
    (hp5 : LChecks ctx hyps p5 (mkInstExpr ls T A)) :
    LChecks ctx hyps (.theoremApp extraAxIdx [E, n, G, k, a, b, T, l, r, A, ls] [p1, p2, p3, p4, p5])
      (mkEq E n G l r A) :=
  fireTableZeroBound extraAxIdx
    (hfits := .cons (.regular hE) (.cons (.regular hn) (.cons (.regular hG)
      (.cons (.regular hk) (.cons (.regular ha) (.cons (.regular hb)
      (.cons (.regular hT) (.cons (.regular hl) (.cons (.regular hr)
      (.cons (.regular hA) (.cons (.regular hls) .nil)))))))))))
    (hprems := rfl) (hconcl := rfl)
    (.cons hp1 (.cons hp2 (.cons hp3 (.cons hp4 (.cons hp5 .nil)))))

/-! ## Section 2: Constructive `subst`, `alpha`, `eqAlign`, and `InstExprW` -/

/-- Decidable syntactic occurrence test on `Preterm`. -/
def occursBool (x : Nat) : Preterm → Bool
  | .var i => i == x
  | .term _ => false
  | .app f a => occursBool x f || occursBool x a

theorem occursBool_eq_true_iff (x : Nat) (e : Preterm) :
    occursBool x e = true ↔ Preterm.Occurs x e := by
  induction e with
  | var i =>
      simp only [occursBool, beq_iff_eq]
      constructor
      · intro h; subst h; exact .var
      · intro h; cases h; rfl
  | term _ =>
      simp only [occursBool, Bool.false_eq_true, false_iff]
      intro h; cases h
  | app f a ihf iha =>
      simp only [occursBool, Bool.or_eq_true, ihf, iha]
      constructor
      · rintro (hf | ha)
        · exact .function hf
        · exact .argument ha
      · intro h; cases h with
        | function hf => exact .inl hf
        | argument ha => exact .inr ha

theorem occursBool_false_iff (x : Nat) (e : Preterm) :
    occursBool x e = false ↔ ¬ Preterm.Occurs x e := by
  rw [← occursBool_eq_true_iff]; cases occursBool x e <;> simp

/-- `Type`-valued syntactic decomposition of a well-typed `expr` preterm. -/
inductive ExprShape : Preterm → Type where
  | var (i : Nat) : ExprShape (.var i)
  | univ (l : Preterm) : ExprShape (mkUniv l)
  | const (c ls : Preterm) : ExprShape (mkConst c ls)
  | app (f a : Preterm) : ExprShape (mkApp f a)
  | lam (x : Nat) (A b : Preterm) : ExprShape (mkLam (.var x) A b)
  | pi (x : Nat) (A b : Preterm) : ExprShape (mkPi (.var x) A b)

/-- Computable syntactic inversion of `LHasType ctx e exprSortIdx` in `Type`. -/
def exprShapeOf {ctx : Context} : (e : Preterm) → LHasType ctx e exprSortIdx → ExprShape e
  | .var i, _ => .var i
  | .app (.term tid) l, ht =>
      if h : tid = univTermIdx then
        h ▸ .univ l
      else
        False.elim (by
          rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
            ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
          · cases hEq
          · cases hEq; exact h rfl
          · simp [mkConst, Preterm.applyArgs] at hEq
          · simp [mkApp, Preterm.applyArgs] at hEq
          · simp [mkLam, Preterm.applyArgs] at hEq
          · simp [mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.term tid) a1) a2, ht =>
      if h1 : tid = constTermIdx then
        h1 ▸ .const a1 a2
      else if h2 : tid = appTermIdx then
        h2 ▸ .app a1 a2
      else
        False.elim (by
          rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
            ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
          · cases hEq
          · simp [mkUniv, Preterm.applyArgs] at hEq
          · simp [mkConst, Preterm.applyArgs] at hEq; exact h1 hEq.1.1
          · simp [mkApp, Preterm.applyArgs] at hEq; exact h2 hEq.1.1
          · simp [mkLam, Preterm.applyArgs] at hEq
          · simp [mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.app (.term tid) (.var x)) A) b, ht =>
      if h1 : tid = lamTermIdx then
        h1 ▸ .lam x A b
      else if h2 : tid = piTermIdx then
        h2 ▸ .pi x A b
      else
        False.elim (by
          rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
            ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
          · cases hEq
          · simp [mkUniv, Preterm.applyArgs] at hEq
          · simp [mkConst, Preterm.applyArgs] at hEq
          · simp [mkApp, Preterm.applyArgs] at hEq
          · simp [mkLam, Preterm.applyArgs] at hEq; exact h1 hEq.1.1.1
          · simp [mkPi, Preterm.applyArgs] at hEq; exact h2 hEq.1.1.1)
  | .term _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.var _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.var _) _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.app (.var _) _) _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.app (.term _) (.term _)) _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.app (.term _) (.app _ _)) _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)
  | .app (.app (.app (.app _ _) _) _) _, ht =>
      False.elim (by
        rcases hasType_expr_inv ht with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
          ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ <;>
          simp [mkUniv, mkConst, mkApp, mkLam, mkPi, Preterm.applyArgs] at hEq)

theorem hasType_mkApp_inv {ctx : Context} {f u : Preterm}
    (h : LHasType ctx (mkApp f u) exprSortIdx) :
    LHasType ctx f exprSortIdx ∧ LHasType ctx u exprSortIdx := by
  rcases hasType_expr_inv h with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
    ⟨f', u', hEq, hf, hu⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
  · cases hEq
  · simp [mkApp, mkUniv, Preterm.applyArgs] at hEq
  · have := (applyArgs_term_inj hEq).1; simp [appTermIdx, constTermIdx] at this
  · obtain ⟨_, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
    rcases hargs with ⟨rfl, rfl⟩; exact ⟨hf, hu⟩
  · simp [mkApp, mkLam, Preterm.applyArgs] at hEq
  · simp [mkApp, mkPi, Preterm.applyArgs] at hEq

theorem hasType_mkLam_inv {ctx : Context} {y : Nat} {A s : Preterm}
    (h : LHasType ctx (mkLam (.var y) A s) exprSortIdx) :
    ctx[y]? = some (.bound exprSortIdx) ∧ LHasType ctx A exprSortIdx ∧ LHasType ctx s exprSortIdx := by
  rcases hasType_expr_inv h with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
    ⟨_, _, hEq, _, _⟩ | ⟨y', A', s', hEq, hy, hA, hs⟩ | ⟨_, _, _, hEq, _, _, _⟩
  · cases hEq
  · simp [mkLam, mkUniv, Preterm.applyArgs] at hEq
  · simp [mkLam, mkConst, Preterm.applyArgs] at hEq
  · simp [mkLam, mkApp, Preterm.applyArgs] at hEq
  · obtain ⟨_, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
    rcases hargs with ⟨rfl, rfl, rfl⟩; exact ⟨hy, hA, hs⟩
  · have := (applyArgs_term_inj hEq).1; simp [lamTermIdx, piTermIdx] at this

theorem hasType_mkPi_inv {ctx : Context} {y : Nat} {A s : Preterm}
    (h : LHasType ctx (mkPi (.var y) A s) exprSortIdx) :
    ctx[y]? = some (.bound exprSortIdx) ∧ LHasType ctx A exprSortIdx ∧ LHasType ctx s exprSortIdx := by
  rcases hasType_expr_inv h with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨_, _, hEq, _, _⟩ |
    ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨y', A', s', hEq, hy, hA, hs⟩
  · cases hEq
  · simp [mkPi, mkUniv, Preterm.applyArgs] at hEq
  · simp [mkPi, mkConst, Preterm.applyArgs] at hEq
  · simp [mkPi, mkApp, Preterm.applyArgs] at hEq
  · have := (applyArgs_term_inj hEq).1; simp [piTermIdx, lamTermIdx] at this
  · obtain ⟨_, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
    rcases hargs with ⟨rfl, rfl, rfl⟩; exact ⟨hy, hA, hs⟩

theorem hasType_mkUniv_inv {ctx : Context} {l : Preterm}
    (h : LHasType ctx (mkUniv l) exprSortIdx) : LHasType ctx l levelSortIdx := by
  rcases hasType_expr_inv h with ⟨_, _, hEq, _, _⟩ | ⟨l', hEq, hl⟩ | ⟨_, _, hEq, _, _⟩ |
    ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
  · cases hEq
  · obtain ⟨_, hargs⟩ := applyArgs_term_inj hEq; simp at hargs; subst hargs; exact hl
  · simp [mkUniv, mkConst, Preterm.applyArgs] at hEq
  · simp [mkUniv, mkApp, Preterm.applyArgs] at hEq
  · simp [mkUniv, mkLam, Preterm.applyArgs] at hEq
  · simp [mkUniv, mkPi, Preterm.applyArgs] at hEq

theorem hasType_mkConst_inv {ctx : Context} {c ls : Preterm}
    (h : LHasType ctx (mkConst c ls) exprSortIdx) :
    LHasType ctx c nameSortIdx ∧ LHasType ctx ls levelsSortIdx := by
  rcases hasType_expr_inv h with ⟨_, _, hEq, _, _⟩ | ⟨_, hEq, _⟩ | ⟨c', ls', hEq, hc, hls⟩ |
    ⟨_, _, hEq, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩ | ⟨_, _, _, hEq, _, _, _⟩
  · cases hEq
  · simp [mkConst, mkUniv, Preterm.applyArgs] at hEq
  · obtain ⟨_, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
    rcases hargs with ⟨rfl, rfl⟩; exact ⟨hc, hls⟩
  · have := (applyArgs_term_inj hEq).1; simp [constTermIdx, appTermIdx] at this
  · simp [mkConst, mkLam, Preterm.applyArgs] at hEq
  · simp [mkConst, mkPi, Preterm.applyArgs] at hEq

/-- Computable syntactic size of a `Preterm` (avoids unexposed `Preterm._sizeOf_inst`). -/
def pretermSize : Preterm → Nat
  | .var _ => 1
  | .term _ => 1
  | .app f a => pretermSize f + pretermSize a + 1

/-- Constructive synthesis of a checked `subst` proof on `CanonOrdered` expressions,
short-circuiting to 1-step `substFresh` whenever `x` does not occur in `b`. -/
def synthSubstCanonAux {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {x : Nat} {a : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx))
    (ha : LHasType ctx a exprSortIdx) (hnxa : ¬ Preterm.Occurs x a) :
    (n : Nat) → (b : Preterm) → (lim : Nat) →
    pretermSize b ≤ n → x < lim → Preterm.VarsBelow lim a →
    LHasType ctx b exprSortIdx → CanonOrdered lim b →
    Σ pf : ProofWitness, PLift (LChecks ctx hyps pf (mkSubst (.var x) a b (replaceVar x a b)))
  | 0, b, _, hsz, _, _, _, _ => False.elim (by cases b <;> simp [pretermSize] at hsz)
  | n + 1, b, lim, hsz, hxlim, hvba, hb, hord =>
      if hoc : occursBool x b = false then
        have hnb : ¬ Preterm.Occurs x b := (occursBool_false_iff x b).mp hoc
        Sigma.mk (.theoremApp substFreshAxIdx [.var x, a, b] [])
          ⟨by rw [replaceVar_not_occurs hnb]; exact check_substFresh hg hx ha hb hnxa hnb⟩
      else
        match exprShapeOf b hb with
        | .var i =>
            if hix : i = x then
              Sigma.mk (.theoremApp substVarAxIdx [.var x, a] [])
                ⟨by subst hix; simpa [replaceVar] using check_substVar hg hx ha hnxa⟩
            else
              Sigma.mk (.theoremApp substFreshAxIdx [.var x, a, .var i] [])
                ⟨by
                  simp only [replaceVar, beq_iff_eq, hix, ↓reduceIte]
                  exact check_substFresh hg hx ha hb hnxa (fun h => by cases h; exact hix rfl)⟩
        | .univ l =>
            have hl := hasType_mkUniv_inv hb
            have hnl : ¬ Preterm.Occurs x (mkUniv l) := fun h => by
              cases h with
              | function hf => cases hf
              | argument hl' => exact atomic_not_occurs_bound hwf (by decide) hl hx hl'
            Sigma.mk (.theoremApp substFreshAxIdx [.var x, a, mkUniv l] [])
              ⟨by rw [replaceVar_not_occurs hnl]; exact check_substFresh hg hx ha hb hnxa hnl⟩
        | .const c ls =>
            have ⟨hc, hls⟩ := hasType_mkConst_inv hb
            have hnc : ¬ Preterm.Occurs x (mkConst c ls) := fun h => by
              cases h with
              | function hf => cases hf with
                | function h0 => cases h0
                | argument hc' => exact atomic_not_occurs_bound hwf (by decide) hc hx hc'
              | argument hls' => exact atomic_not_occurs_bound hwf (by decide) hls hx hls'
            Sigma.mk (.theoremApp substFreshAxIdx [.var x, a, mkConst c ls] [])
              ⟨by rw [replaceVar_not_occurs hnc]; exact check_substFresh hg hx ha hb hnxa hnc⟩
        | .app f u =>
            have ⟨hf, hu⟩ := hasType_mkApp_inv hb
            have hf' := replaceVar_hasType_of_canonOrdered hwf hx hxlim ha hf hord.1.2
            have hu' := replaceVar_hasType_of_canonOrdered hwf hx hxlim ha hu hord.2
            let rf := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n f lim
              (by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega) hxlim hvba hf hord.1.2
            let ru := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n u lim
              (by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega) hxlim hvba hu hord.2
            Sigma.mk (.theoremApp substAppAxIdx
                [.var x, a, f, u, replaceVar x a f, replaceVar x a u] [rf.1, ru.1])
              ⟨check_substApp hg hx ha hf hu hf' hu' hnxa
                (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
                rf.2.down ru.2.down⟩
        | .lam y A s =>
            have ⟨hy, hA, hs⟩ := hasType_mkLam_inv hb
            have hord' : lim ≤ y ∧ ¬ Preterm.Occurs y A ∧
                CanonOrdered (y + 1) A ∧ CanonOrdered (y + 1) s := by
              simpa [mkLam, Preterm.applyArgs, CanonOrdered] using hord
            have hne : x ≠ y := by omega
            have hne' : y ≠ x := hne.symm
            have hnya : ¬ Preterm.Occurs y a := not_occurs_of_varsBelow hord'.1 hvba
            have hnyc : ¬ Preterm.Occurs y (replaceVar x a A) := fun h => by
              rcases occurs_replaceVar_iff.mp h with ⟨_, ha'⟩ | ⟨_, hA'⟩
              · exact hnya ha'
              · exact hord'.2.1 hA'
            have hA' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hA hord'.2.2.1
            have hs' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hs hord'.2.2.2
            let rA := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n A (y + 1)
              (by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega)
              (varsBelow_mono (by omega) hvba) hA hord'.2.2.1
            let rs := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n s (y + 1)
              (by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega)
              (varsBelow_mono (by omega) hvba) hs hord'.2.2.2
            Sigma.mk (.theoremApp substLamAxIdx
                [.var x, .var y, a, A, replaceVar x a A, s, replaceVar x a s] [rA.1, rs.1])
              ⟨by
                simp only [mkLam, Preterm.applyArgs, replaceVar, beq_iff_eq, hne', ↓reduceIte]
                exact check_substLam hg hx hy hne ha hA hA' hs hs'
                  hnxa (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
                  hnya hord'.2.1 hnyc rA.2.down rs.2.down⟩
        | .pi y A s =>
            have ⟨hy, hA, hs⟩ := hasType_mkPi_inv hb
            have hord' : lim ≤ y ∧ ¬ Preterm.Occurs y A ∧
                CanonOrdered (y + 1) A ∧ CanonOrdered (y + 1) s := by
              simpa [mkPi, Preterm.applyArgs, CanonOrdered] using hord
            have hne : x ≠ y := by omega
            have hne' : y ≠ x := hne.symm
            have hnya : ¬ Preterm.Occurs y a := not_occurs_of_varsBelow hord'.1 hvba
            have hnyc : ¬ Preterm.Occurs y (replaceVar x a A) := fun h => by
              rcases occurs_replaceVar_iff.mp h with ⟨_, ha'⟩ | ⟨_, hA'⟩
              · exact hnya ha'
              · exact hord'.2.1 hA'
            have hA' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hA hord'.2.2.1
            have hs' := replaceVar_hasType_of_canonOrdered hwf hx (by omega) ha hs hord'.2.2.2
            let rA := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n A (y + 1)
              (by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega)
              (varsBelow_mono (by omega) hvba) hA hord'.2.2.1
            let rs := synthSubstCanonAux (hyps := hyps) hwf hg hx ha hnxa n s (y + 1)
              (by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega)
              (varsBelow_mono (by omega) hvba) hs hord'.2.2.2
            Sigma.mk (.theoremApp substPiAxIdx
                [.var x, .var y, a, A, replaceVar x a A, s, replaceVar x a s] [rA.1, rs.1])
              ⟨by
                simp only [mkPi, Preterm.applyArgs, replaceVar, beq_iff_eq, hne', ↓reduceIte]
                exact check_substPi hg hx hy hne ha hA hA' hs hs'
                  hnxa (not_occurs_replaceVar_self hnxa) (not_occurs_replaceVar_self hnxa)
                  hnya hord'.2.1 hnyc rA.2.down rs.2.down⟩

theorem not_occurs_var_of_ne {x y : Nat} (h : x ≠ y) : ¬ Preterm.Occurs x (.var y) := by
  intro hoc; cases hoc; exact h rfl

/-- Constructive checked `subst` witness for any `CanonOrdered` expression. -/
def synthSubstCanon {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {lim x : Nat} {a b : Preterm}
    (hx : ctx[x]? = some (.bound exprSortIdx)) (hxlim : x < lim)
    (ha : LHasType ctx a exprSortIdx) (hvba : Preterm.VarsBelow lim a) (hnxa : ¬ Preterm.Occurs x a)
    (hb : LHasType ctx b exprSortIdx) (hord : CanonOrdered lim b) :
    Σ pf : ProofWitness, PLift (LChecks ctx hyps pf (mkSubst (.var x) a b (replaceVar x a b))) :=
  synthSubstCanonAux hwf hg hx ha hnxa (pretermSize b) b lim (Nat.le_refl _) hxlim hvba hb hord

/-- Constructive two-sided canonicalization witness in `extCtx ctx k`, short-circuiting to
1-step `alphaRefl` whenever `e = canonAt d [] e`. -/
def synthAlphaCanonBothAux {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    (k : Nat) :
    (n : Nat) → (e : Preterm) → (d : Nat) →
    pretermSize e ≤ n → ctx.length ≤ d → d + binderDepthOf e ≤ ctx.length + k →
    LHasType ctx e exprSortIdx →
    Σ (p1 p2 : ProofWitness),
      PLift (LChecks (extCtx ctx k) hyps p1 (mkAlpha e (canonAt d [] e)) ∧
             LChecks (extCtx ctx k) hyps p2 (mkAlpha (canonAt d [] e) e))
  | 0, e, _, hsz, _, _, _ => False.elim (by cases e <;> simp [pretermSize] at hsz)
  | n + 1, e, d, hsz, hd, hroom, ht =>
      if hEq : e = canonAt d [] e then
        have htk : LHasType (extCtx ctx k) e exprSortIdx := ht.weakenContext _
        Sigma.mk (.theoremApp alphaReflAxIdx [e] [])
          (Sigma.mk (.theoremApp alphaReflAxIdx [e] [])
            ⟨by rw [← hEq]; exact ⟨check_alphaRefl htk, check_alphaRefl htk⟩⟩)
      else
        have hwfK := extCtx_wellFormed hwf k
        have hgK := extCtx_groundRegular hg k
        have hvb : Preterm.VarsBelow d e := varsBelow_mono hd ht.varsBelow
        match exprShapeOf e ht with
        | .var i =>
            have htk : LHasType (extCtx ctx k) (.var i) exprSortIdx := ht.weakenContext _
            Sigma.mk (.theoremApp alphaReflAxIdx [.var i] [])
              (Sigma.mk (.theoremApp alphaReflAxIdx [.var i] [])
                ⟨⟨check_alphaRefl htk, check_alphaRefl htk⟩⟩)
        | .univ l =>
            have hl := hasType_mkUniv_inv ht
            have htk : LHasType (extCtx ctx k) (mkUniv l) exprSortIdx := ht.weakenContext _
            Sigma.mk (.theoremApp alphaReflAxIdx [mkUniv l] [])
              (Sigma.mk (.theoremApp alphaReflAxIdx [mkUniv l] [])
                ⟨by
                  rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hl]
                  exact ⟨check_alphaRefl htk, check_alphaRefl htk⟩⟩)
        | .const c ls =>
            have ⟨hc, hls⟩ := hasType_mkConst_inv ht
            have htk : LHasType (extCtx ctx k) (mkConst c ls) exprSortIdx := ht.weakenContext _
            Sigma.mk (.theoremApp alphaReflAxIdx [mkConst c ls] [])
              (Sigma.mk (.theoremApp alphaReflAxIdx [mkConst c ls] [])
                ⟨by
                  rw [canonAt_mkConst,
                    canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hc,
                    canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hls]
                  exact ⟨check_alphaRefl htk, check_alphaRefl htk⟩⟩)
        | .app f a =>
            have ⟨hf, ha⟩ := hasType_mkApp_inv ht
            have hroom' : d + max (binderDepthOf f) (binderDepthOf a) ≤ ctx.length + k := by
              simpa [binderDepthOf_mkApp] using hroom
            let rf := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n f d
              (by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega) hd (by omega) hf
            let ra := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n a d
              (by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega) hd (by omega) ha
            have hfK := hf.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have haK := ha.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have hfC := canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hf
            have haC := canonAt_hasType_expr (d := d) (k := k) (env := []) hwf hd
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
            Sigma.mk (.theoremApp alphaAppAxIdx [f, canonAt d [] f, a, canonAt d [] a] [rf.1, ra.1])
              (Sigma.mk (.theoremApp alphaAppAxIdx [canonAt d [] f, f, canonAt d [] a, a] [rf.2.1, ra.2.1])
                ⟨by
                  rw [canonAt_mkApp]
                  exact ⟨check_alphaApp hfK hfC haK haC rf.2.2.down.1 ra.2.2.down.1,
                         check_alphaApp hfC hfK haC haK rf.2.2.down.2 ra.2.2.down.2⟩⟩)
        | .lam x A b =>
            have ⟨hx, hA, hb⟩ := hasType_mkLam_inv ht
            have hroom' : d + 1 + max (binderDepthOf A) (binderDepthOf b) ≤ ctx.length + k := by
              rw [binderDepthOf_mkLam] at hroom; omega
            have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
            have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt hxlt]; exact hx
            have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
            have hne : x ≠ d := by omega
            let rA := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n A (d + 1)
              (by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega) (by omega) hA
            let rb := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n b (d + 1)
              (by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega) (by omega) hb
            have hAK := hA.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have hbK := hb.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have hAC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega)
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
            have hbC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega)
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
            have hb'Eq : replaceVar x (.var d) (canonAt (d + 1) [] b) = canonAt (d + 1) [(x, d)] b :=
              replaceVar_canonAt (by omega) (fun _ h => by simp at h)
            have hnotDb : ¬ Preterm.Occurs d (canonAt (d + 1) [] b) :=
              not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb.2)
            have hbBack : replaceVar d (.var x) (canonAt (d + 1) [(x, d)] b) = canonAt (d + 1) [] b := by
              rw [← hb'Eq]; exact replaceVar_inv_var hnotDb
            have hnotXb' : ¬ Preterm.Occurs x (canonAt (d + 1) [(x, d)] b) := by
              rw [← hb'Eq]
              exact not_occurs_replaceVar_self (not_occurs_var_of_ne hne)
            have hordB : CanonOrdered (d + 1) (canonAt (d + 1) [] b) :=
              canonAt_canonOrdered_expr hwf (fun _ h => by simp at h) (fun _ h => by simp at h)
                (varsBelow_mono (Nat.le_succ d) hvb.2) hb
            have hordB' : CanonOrdered (d + 1) (canonAt (d + 1) [(x, d)] b) :=
              canonAt_canonOrdered_expr hwf
                (fun p hp => by simp at hp; subst hp; exact hx)
                (fun p hp => by simp at hp; subst hp; exact Nat.lt_succ_self d)
                (varsBelow_mono (Nat.le_succ d) hvb.2) hb
            have hb'T : LHasType (extCtx ctx k) (canonAt (d + 1) [(x, d)] b) exprSortIdx :=
              canonAt_hasType_expr hwf (by omega)
                (fun p hp => by simp at hp; subst hp; exact hx)
                (fun p hp => by simp at hp; subst hp; exact hdK) (by omega) hb
            let rSub1 := synthSubstCanon (hyps := hyps) hwfK hgK hxK (by omega)
              (Preterm.HasType.var hdK) (by simp [Preterm.VarsBelow])
              (not_occurs_var_of_ne hne) hbC hordB
            let rSub2 := synthSubstCanon (hyps := hyps) hwfK hgK hdK (Nat.lt_succ_self d)
              (Preterm.HasType.var hxK) (by simp [Preterm.VarsBelow]; omega)
              (not_occurs_var_of_ne hne.symm) hb'T hordB'
            let A_c := canonAt (d + 1) [] A
            let b_c := canonAt (d + 1) [] b
            let b_c' := canonAt (d + 1) [(x, d)] b
            let pCong1 := ProofWitness.theoremApp alphaLamCongAxIdx [.var x, A, A_c, b, b_c] [rA.1, rb.1]
            let pCong2 := ProofWitness.theoremApp alphaLamCongAxIdx [.var x, A_c, A, b_c, b] [rA.2.1, rb.2.1]
            let pRen1 := ProofWitness.theoremApp alphaLamRenameAxIdx [.var x, .var d, A_c, b_c, b_c'] [rSub1.1]
            let pRen2 := ProofWitness.theoremApp alphaLamRenameAxIdx [.var d, .var x, A_c, b_c', b_c] [rSub2.1]
            let p1 := smartAlphaTrans
              (mkLam (.var x) A b) (mkLam (.var x) A_c b_c) (mkLam (.var d) A_c b_c') pCong1 pRen1
            let p2 := smartAlphaTrans
              (mkLam (.var d) A_c b_c') (mkLam (.var x) A_c b_c) (mkLam (.var x) A b) pRen2 pCong2
            Sigma.mk p1 (Sigma.mk p2 ⟨by
              rw [canonAt_mkLam]
              have hSub1 : LChecks (extCtx ctx k) hyps rSub1.1 (mkSubst (.var x) (.var d) b_c b_c') := by
                dsimp only [b_c, b_c']; rw [← hb'Eq]; exact rSub1.2.down
              have hSub2 : LChecks (extCtx ctx k) hyps rSub2.1 (mkSubst (.var d) (.var x) b_c' b_c) := by
                dsimp only [b_c, b_c']; rw [← hbBack]; exact rSub2.2.down
              have hC1 := check_alphaLamCong hgK hxK hAK hAC hbK hbC rA.2.2.down.1 rb.2.2.down.1
              have hC2 := check_alphaLamCong hgK hxK hAC hAK hbC hbK rA.2.2.down.2 rb.2.2.down.2
              have hR1 := check_alphaLamRename hgK hxK hdK hne hAC hbC hb'T hnotDb hnotXb' hSub1
              have hR2 := check_alphaLamRename hgK hdK hxK hne.symm hAC hb'T hbC hnotXb' hnotDb hSub2
              exact ⟨check_smartAlphaTrans (hasType_mkLam hxK hAK hbK) (hasType_mkLam hxK hAC hbC)
                  (hasType_mkLam hdK hAC hb'T) hC1 hR1,
                check_smartAlphaTrans (hasType_mkLam hdK hAC hb'T) (hasType_mkLam hxK hAC hbC)
                  (hasType_mkLam hxK hAK hbK) hR2 hC2⟩⟩)
        | .pi x A b =>
            have ⟨hx, hA, hb⟩ := hasType_mkPi_inv ht
            have hroom' : d + 1 + max (binderDepthOf A) (binderDepthOf b) ≤ ctx.length + k := by
              rw [binderDepthOf_mkPi] at hroom; omega
            have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
            have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt hxlt]; exact hx
            have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
            have hne : x ≠ d := by omega
            let rA := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n A (d + 1)
              (by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega) (by omega) hA
            let rb := synthAlphaCanonBothAux (hyps := hyps) hwf hg k n b (d + 1)
              (by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega) (by omega) (by omega) hb
            have hAK := hA.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have hbK := hb.weakenContext (List.replicate k (Binder.bound exprSortIdx))
            have hAC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega)
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
            have hbC := canonAt_hasType_expr (d := d + 1) (k := k) (env := []) hwf (by omega)
              (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
            have hb'Eq : replaceVar x (.var d) (canonAt (d + 1) [] b) = canonAt (d + 1) [(x, d)] b :=
              replaceVar_canonAt (by omega) (fun _ h => by simp at h)
            have hnotDb : ¬ Preterm.Occurs d (canonAt (d + 1) [] b) :=
              not_occurs_canonAt_nil (Nat.lt_succ_self d) (not_occurs_of_varsBelow (Nat.le_refl d) hvb.2)
            have hbBack : replaceVar d (.var x) (canonAt (d + 1) [(x, d)] b) = canonAt (d + 1) [] b := by
              rw [← hb'Eq]; exact replaceVar_inv_var hnotDb
            have hnotXb' : ¬ Preterm.Occurs x (canonAt (d + 1) [(x, d)] b) := by
              rw [← hb'Eq]
              exact not_occurs_replaceVar_self (not_occurs_var_of_ne hne)
            have hordB : CanonOrdered (d + 1) (canonAt (d + 1) [] b) :=
              canonAt_canonOrdered_expr hwf (fun _ h => by simp at h) (fun _ h => by simp at h)
                (varsBelow_mono (Nat.le_succ d) hvb.2) hb
            have hordB' : CanonOrdered (d + 1) (canonAt (d + 1) [(x, d)] b) :=
              canonAt_canonOrdered_expr hwf
                (fun p hp => by simp at hp; subst hp; exact hx)
                (fun p hp => by simp at hp; subst hp; exact Nat.lt_succ_self d)
                (varsBelow_mono (Nat.le_succ d) hvb.2) hb
            have hb'T : LHasType (extCtx ctx k) (canonAt (d + 1) [(x, d)] b) exprSortIdx :=
              canonAt_hasType_expr hwf (by omega)
                (fun p hp => by simp at hp; subst hp; exact hx)
                (fun p hp => by simp at hp; subst hp; exact hdK) (by omega) hb
            let rSub1 := synthSubstCanon (hyps := hyps) hwfK hgK hxK (by omega)
              (Preterm.HasType.var hdK) (by simp [Preterm.VarsBelow])
              (not_occurs_var_of_ne hne) hbC hordB
            let rSub2 := synthSubstCanon (hyps := hyps) hwfK hgK hdK (Nat.lt_succ_self d)
              (Preterm.HasType.var hxK) (by simp [Preterm.VarsBelow]; omega)
              (not_occurs_var_of_ne hne.symm) hb'T hordB'
            let A_c := canonAt (d + 1) [] A
            let b_c := canonAt (d + 1) [] b
            let b_c' := canonAt (d + 1) [(x, d)] b
            let pCong1 := ProofWitness.theoremApp alphaPiCongAxIdx [.var x, A, A_c, b, b_c] [rA.1, rb.1]
            let pCong2 := ProofWitness.theoremApp alphaPiCongAxIdx [.var x, A_c, A, b_c, b] [rA.2.1, rb.2.1]
            let pRen1 := ProofWitness.theoremApp alphaPiRenameAxIdx [.var x, .var d, A_c, b_c, b_c'] [rSub1.1]
            let pRen2 := ProofWitness.theoremApp alphaPiRenameAxIdx [.var d, .var x, A_c, b_c', b_c] [rSub2.1]
            let p1 := smartAlphaTrans
              (mkPi (.var x) A b) (mkPi (.var x) A_c b_c) (mkPi (.var d) A_c b_c') pCong1 pRen1
            let p2 := smartAlphaTrans
              (mkPi (.var d) A_c b_c') (mkPi (.var x) A_c b_c) (mkPi (.var x) A b) pRen2 pCong2
            Sigma.mk p1 (Sigma.mk p2 ⟨by
              rw [canonAt_mkPi]
              have hSub1 : LChecks (extCtx ctx k) hyps rSub1.1 (mkSubst (.var x) (.var d) b_c b_c') := by
                dsimp only [b_c, b_c']; rw [← hb'Eq]; exact rSub1.2.down
              have hSub2 : LChecks (extCtx ctx k) hyps rSub2.1 (mkSubst (.var d) (.var x) b_c' b_c) := by
                dsimp only [b_c, b_c']; rw [← hbBack]; exact rSub2.2.down
              have hC1 := check_alphaPiCong hgK hxK hAK hAC hbK hbC rA.2.2.down.1 rb.2.2.down.1
              have hC2 := check_alphaPiCong hgK hxK hAC hAK hbC hbK rA.2.2.down.2 rb.2.2.down.2
              have hR1 := check_alphaPiRename hgK hxK hdK hne hAC hbC hb'T hnotDb hnotXb' hSub1
              have hR2 := check_alphaPiRename hgK hdK hxK hne.symm hAC hb'T hbC hnotXb' hnotDb hSub2
              exact ⟨check_smartAlphaTrans (hasType_mkPi hxK hAK hbK) (hasType_mkPi hxK hAC hbC)
                  (hasType_mkPi hdK hAC hb'T) hC1 hR1,
                check_smartAlphaTrans (hasType_mkPi hdK hAC hb'T) (hasType_mkPi hxK hAC hbC)
                  (hasType_mkPi hxK hAK hbK) hR2 hC2⟩⟩)

/-- Constructive checked `alpha` witness from `CanonEq`, short-circuiting to 0-dummy
1-step `alphaRefl` whenever `e₁ = e₂`. -/
def synthAlphaOfCanonEq {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {e₁ e₂ : Preterm}
    (ht₁ : LHasType ctx e₁ exprSortIdx) (ht₂ : LHasType ctx e₂ exprSortIdx)
    (hc : CanonEq e₁ e₂) :
    CheckedW ctx hyps (mkAlpha e₁ e₂) :=
  if hEq : e₁ = e₂ then
    Sigma.mk 0 (Sigma.mk (.theoremApp alphaReflAxIdx [e₁] [])
      ⟨by subst hEq; simpa [extCtx_zero] using check_alphaRefl (hyps := hyps) ht₁⟩)
  else
    let k := max (binderDepthOf e₁) (binderDepthOf e₂)
    let r1 := synthAlphaCanonBothAux (hyps := hyps) hwf hg k (pretermSize e₁) e₁ ctx.length
      (Nat.le_refl _) (Nat.le_refl _) (by omega) ht₁
    let r2 := synthAlphaCanonBothAux (hyps := hyps) hwf hg k (pretermSize e₂) e₂ ctx.length
      (Nat.le_refl _) (Nat.le_refl _) (by omega) ht₂
    have hcanEq : canonAt ctx.length [] e₁ = canonAt ctx.length [] e₂ :=
      hc ctx.length ht₁.varsBelow ht₂.varsBelow
    have hC := canonAt_hasType_expr (d := ctx.length) (k := k) (env := []) hwf (Nat.le_refl _)
      (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ht₁
    Sigma.mk k (Sigma.mk (smartAlphaTrans e₁ (canonAt ctx.length [] e₁) e₂ r1.1 r2.2.1)
      ⟨check_smartAlphaTrans (ht₁.weakenContext _) hC (ht₂.weakenContext _)
        r1.2.2.down.1 (by rw [hcanEq]; exact r2.2.2.down.2)⟩)

/-- Constructive checked alignment of an `eq` proof's `(a, b, A)` to `CanonEq` `(a₁, b₁, A₁)`,
short-circuiting to a 0-step no-op whenever `a = a₁ ∧ b = b₁ ∧ A = A₁`. -/
def eqAlignWitness {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {E n G a b A a₁ b₁ A₁ : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType ctx G scopeSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (ha1 : LHasType ctx a₁ exprSortIdx) (hb1 : LHasType ctx b₁ exprSortIdx)
    (hA1 : LHasType ctx A₁ exprSortIdx)
    (hca : CanonEq a a₁) (hcb : CanonEq b b₁) (hcA : CanonEq A A₁)
    (pf : ProofWitness) (hpf : LChecks ctx hyps pf (mkEq E n G a b A)) :
    CheckedW ctx hyps (mkEq E n G a₁ b₁ A₁) :=
  if hSame : a = a₁ ∧ b = b₁ ∧ A = A₁ then
    Sigma.mk 0 (Sigma.mk pf ⟨by
      obtain ⟨rfl, rfl, rfl⟩ := hSame
      simpa [extCtx_zero] using hpf⟩)
  else
    let wa := synthAlphaOfCanonEq (hyps := hyps) hwf hg ha ha1 hca
    let wb := synthAlphaOfCanonEq (hyps := hyps) hwf hg hb hb1 hcb
    let wA := synthAlphaOfCanonEq (hyps := hyps) hwf hg hA hA1 hcA
    let k := max wa.1 (max wb.1 wA.1)
    Sigma.mk k (Sigma.mk
      (smartEqAlpha E n G a b a₁ b₁ A A₁ pf wa.2.1 wb.2.1 wA.2.1)
      ⟨check_smartEqAlpha (hE.weakenContext _) (hn.weakenContext _) (hG.weakenContext _)
        (ha.weakenContext _) (hb.weakenContext _) (ha1.weakenContext _) (hb1.weakenContext _)
        (hA.weakenContext _) (hA1.weakenContext _)
        (hpf.weakenContext _)
        (extCtx_lchecks_mono (by omega) wa.2.2.down)
        (extCtx_lchecks_mono (by omega) wb.2.2.down)
        (extCtx_lchecks_mono (by omega) wA.2.2.down)⟩)

/-- Constructive checked alignment of an `eq` proof's `(a', b', A')` to
`(canonAt base [] a, canonAt base [] b, canonAt base [] A)`. -/
def eqAlignToCanonWitness {ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {base k : Nat} {E n G a' b' A' a b A : Preterm}
    (hbase : ctx.length ≤ base)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hG : LHasType (extCtx ctx k) G scopeSortIdx)
    (ha' : LHasType (extCtx ctx k) a' exprSortIdx)
    (hb' : LHasType (extCtx ctx k) b' exprSortIdx)
    (hA' : LHasType (extCtx ctx k) A' exprSortIdx)
    (ha : LHasType ctx a exprSortIdx) (hb : LHasType ctx b exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    (hca : CanonEq a' a) (hcb : CanonEq b' b) (hcA : CanonEq A' A)
    (pf : ProofWitness) (hpf : LChecks (extCtx ctx k) hyps pf (mkEq E n G a' b' A')) :
    CheckedW ctx hyps (mkEq E n G (canonAt base [] a) (canonAt base [] b) (canonAt base [] A)) :=
  let k1 := max k (base - ctx.length + max (binderDepthOf a) (max (binderDepthOf b) (binderDepthOf A)))
  have hca' : CanonEq a' (canonAt base [] a) :=
    canonEq_trans hca (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase ha.varsBelow) ha))
  have hcb' : CanonEq b' (canonAt base [] b) :=
    canonEq_trans hcb (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase hb.varsBelow) hb))
  have hcA' : CanonEq A' (canonAt base [] A) :=
    canonEq_trans hcA (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono hbase hA.varsBelow) hA))
  have hca_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
  have hcb_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
  have hcA_t := canonAt_hasType_expr (d := base) (k := k1) (env := []) hwf hbase
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  let w2 := eqAlignWitness (extCtx_wellFormed hwf k1) (extCtx_groundRegular hg k1)
    (hE.weakenContext _) (hn.weakenContext _) (extCtx_hasType_mono (Nat.le_max_left _ _) hG)
    (extCtx_hasType_mono (Nat.le_max_left _ _) ha')
    (extCtx_hasType_mono (Nat.le_max_left _ _) hb')
    (extCtx_hasType_mono (Nat.le_max_left _ _) hA')
    hca_t hcb_t hcA_t hca' hcb' hcA' pf (extCtx_lchecks_mono (Nat.le_max_left _ _) hpf)
  Sigma.mk (k1 + w2.1) (Sigma.mk w2.2.1 ⟨by rw [← extCtx_add]; exact w2.2.2.down⟩)

/-- `Type`-valued twin of `InstExprAlpha`: carries checked witnesses for atomic `inst`/`instList` leaves. -/
inductive InstExprW (ctx : Context) (hyps : List Preterm) (ls : Preterm) :
    List (Nat × Nat) → Preterm → Preterm → Type where
  | var {ρ : List (Nat × Nat)} {i j : Nat} :
      ctx[i]? = some (.bound exprSortIdx) → ctx[j]? = some (.bound exprSortIdx) →
      lookupPair ρ i j → InstExprW ctx hyps ls ρ (.var i) (.var j)
  | univ {ρ : List (Nat × Nat)} {l₁ l₂ : Preterm} :
      LHasType ctx l₁ levelSortIdx → LHasType ctx l₂ levelSortIdx →
      CheckedW ctx hyps (mkInst ls l₁ l₂) →
      InstExprW ctx hyps ls ρ (mkUniv l₁) (mkUniv l₂)
  | const {ρ : List (Nat × Nat)} {c xs ys : Preterm} :
      LHasType ctx c nameSortIdx → LHasType ctx xs levelsSortIdx → LHasType ctx ys levelsSortIdx →
      CheckedW ctx hyps (mkInstList ls xs ys) →
      InstExprW ctx hyps ls ρ (mkConst c xs) (mkConst c ys)
  | app {ρ : List (Nat × Nat)} {f₁ f₂ a₁ a₂ : Preterm} :
      InstExprW ctx hyps ls ρ f₁ f₂ → InstExprW ctx hyps ls ρ a₁ a₂ →
      InstExprW ctx hyps ls ρ (mkApp f₁ a₁) (mkApp f₂ a₂)
  | lam {ρ : List (Nat × Nat)} {x y : Nat} {A₁ A₂ b₁ b₂ : Preterm} :
      ctx[x]? = some (.bound exprSortIdx) → ctx[y]? = some (.bound exprSortIdx) →
      InstExprW ctx hyps ls ρ A₁ A₂ →
      InstExprW ctx hyps ls ((x, y) :: ρ) b₁ b₂ →
      InstExprW ctx hyps ls ρ (mkLam (.var x) A₁ b₁) (mkLam (.var y) A₂ b₂)
  | pi {ρ : List (Nat × Nat)} {x y : Nat} {A₁ A₂ b₁ b₂ : Preterm} :
      ctx[x]? = some (.bound exprSortIdx) → ctx[y]? = some (.bound exprSortIdx) →
      InstExprW ctx hyps ls ρ A₁ A₂ →
      InstExprW ctx hyps ls ((x, y) :: ρ) b₁ b₂ →
      InstExprW ctx hyps ls ρ (mkPi (.var x) A₁ b₁) (mkPi (.var y) A₂ b₂)

def InstExprW.mono_rho {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    {ρ₁ ρ₂ : List (Nat × Nat)} {a b : Preterm}
    (h : ∀ i j, lookupPair ρ₁ i j → lookupPair ρ₂ i j) :
    InstExprW ctx hyps ls ρ₁ a b → InstExprW ctx hyps ls ρ₂ a b
  | .var hi hj hlp => .var hi hj (h _ _ hlp)
  | .univ hl₁ hl₂ w => .univ hl₁ hl₂ w
  | .const hc hxs hys w => .const hc hxs hys w
  | .app hf ha => .app (hf.mono_rho h) (ha.mono_rho h)
  | .lam hx hy hA hb =>
      .lam hx hy (hA.mono_rho h) (hb.mono_rho (fun i j hlp => by
        rcases hlp with ⟨rfl, rfl⟩ | ⟨hne1, hne2, hlp'⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hne1, hne2, h i j hlp'⟩))
  | .pi hx hy hA hb =>
      .pi hx hy (hA.mono_rho h) (hb.mono_rho (fun i j hlp => by
        rcases hlp with ⟨rfl, rfl⟩ | ⟨hne1, hne2, hlp'⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hne1, hne2, h i j hlp'⟩))

def InstExprW.weakenExt {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (k : Nat) {ρ : List (Nat × Nat)} {a b : Preterm} :
    InstExprW ctx hyps ls ρ a b → InstExprW (extCtx ctx k) hyps ls ρ a b
  | .var hi hj hlp =>
      .var (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hi).1]; exact hi)
           (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hj).1]; exact hj) hlp
  | .univ hl₁ hl₂ w =>
      .univ (hl₁.weakenContext _) (hl₂.weakenContext _)
        (Sigma.mk w.1 (Sigma.mk w.2.1 ⟨by
          have h1 : extCtx (extCtx ctx k) w.1 = extCtx ctx (k + w.1) := extCtx_add ctx k w.1
          rw [h1]; exact extCtx_lchecks_mono (by omega) w.2.2.down⟩))
  | .const hc hxs hys w =>
      .const (hc.weakenContext _) (hxs.weakenContext _) (hys.weakenContext _)
        (Sigma.mk w.1 (Sigma.mk w.2.1 ⟨by
          have h1 : extCtx (extCtx ctx k) w.1 = extCtx ctx (k + w.1) := extCtx_add ctx k w.1
          rw [h1]; exact extCtx_lchecks_mono (by omega) w.2.2.down⟩))
  | .app hf ha => .app (hf.weakenExt k) (ha.weakenExt k)
  | .lam hx hy hA hb =>
      .lam (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
           (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hy).1]; exact hy)
           (hA.weakenExt k) (hb.weakenExt k)
  | .pi hx hy hA hb =>
      .pi (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hx).1]; exact hx)
          (by rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hy).1]; exact hy)
          (hA.weakenExt k) (hb.weakenExt k)

def InstExprW.peelDummy {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    {ρ : List (Nat × Nat)} {a b : Preterm} :
    InstExprW (extCtx ctx 1) hyps ls ρ a b →
    Preterm.VarsBelow ctx.length a → Preterm.VarsBelow ctx.length b →
    InstExprW ctx hyps ls ρ a b
  | .var hi hj hlp, hva, hvb =>
      .var (by rw [extCtx_getElem?_lt hva] at hi; exact hi)
           (by rw [extCtx_getElem?_lt hvb] at hj; exact hj) hlp
  | .univ hl₁ hl₂ w, hva, hvb =>
      .univ (hasType_dropExt hl₁ hva.2) (hasType_dropExt hl₂ hvb.2)
        (Sigma.mk (1 + w.1) (Sigma.mk w.2.1 ⟨by rw [← extCtx_add]; exact w.2.2.down⟩))
  | .const hc hxs hys w, hva, hvb =>
      .const (hasType_dropExt hc hva.1.2) (hasType_dropExt hxs hva.2)
        (hasType_dropExt hys hvb.2)
        (Sigma.mk (1 + w.1) (Sigma.mk w.2.1 ⟨by rw [← extCtx_add]; exact w.2.2.down⟩))
  | .app hf ha, hva, hvb =>
      .app (hf.peelDummy hva.1.2 hvb.1.2) (ha.peelDummy hva.2 hvb.2)
  | .lam hx hy hA hb, hva, hvb =>
      .lam (by rw [extCtx_getElem?_lt hva.1.1.2] at hx; exact hx)
           (by rw [extCtx_getElem?_lt hvb.1.1.2] at hy; exact hy)
           (hA.peelDummy hva.1.2 hvb.1.2) (hb.peelDummy hva.2 hvb.2)
  | .pi hx hy hA hb, hva, hvb =>
      .pi (by rw [extCtx_getElem?_lt hva.1.1.2] at hx; exact hx)
          (by rw [extCtx_getElem?_lt hvb.1.1.2] at hy; exact hy)
          (hA.peelDummy hva.1.2 hvb.1.2) (hb.peelDummy hva.2 hvb.2)

/-! Prop-side inversion helpers for `AlphaEqUnder` so `InstExprW.alpha_left`/`alpha_right`
stay 100% computable in `Type`. -/

theorem alphaEq_var_left_inv {ctx : Context} {ρ : List (Nat × Nat)} {a₁ : Preterm} {j : Nat}
    (hj : ctx[j]? = some (.bound exprSortIdx)) (hα : LAlphaEqUnder ctx ρ a₁ (.var j)) :
    ∃ i, a₁ = .var i ∧ ctx[i]? = some (.bound exprSortIdx) ∧ lookupPair ρ i j := by
  generalize heq : Preterm.var j = e at hα
  cases hα with
  | bvar hci hcj hlp => cases heq; rw [hj] at hcj; cases hcj; exact ⟨_, rfl, hci, hlp⟩
  | rvar hci _ => cases heq; rw [hj] at hci; cases hci
  | @term _ _ _ _ args₂ _ _ _ _ _ =>
      cases args₂ using List.reverseRecOn with
      | nil => simp [Preterm.applyArgs] at heq
      | append_singleton _ _ => rw [Preterm.applyArgs_append] at heq; simp [Preterm.applyArgs] at heq

theorem lookupPair_of_map_swap {ρ : List (Nat × Nat)} {i j : Nat}
    (h : lookupPair (ρ.map Prod.swap) j i) : lookupPair ρ i j := by
  induction ρ with
  | nil => exact h.symm
  | cons p ps ih =>
      rcases p with ⟨a, b⟩
      simp only [List.map_cons, Prod.swap_prod_mk, lookupPair] at h ⊢
      rcases h with ⟨rfl, rfl⟩ | ⟨hne1, hne2, h'⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨hne2, hne1, ih h'⟩

theorem alphaEq_var_right_inv {ctx : Context} {ρ : List (Nat × Nat)} {i : Nat} {b₂ : Preterm}
    (hi : ctx[i]? = some (.bound exprSortIdx)) (hα : LAlphaEqUnder ctx ρ (.var i) b₂) :
    ∃ j, b₂ = .var j ∧ ctx[j]? = some (.bound exprSortIdx) ∧ lookupPair ρ i j := by
  obtain ⟨j, hEq, hj, hlp⟩ := alphaEq_var_left_inv hi (alphaEqUnder_symm hα)
  exact ⟨j, hEq, hj, lookupPair_of_map_swap hlp⟩

theorem alphaEq_univ_left_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ : List (Nat × Nat)} {a₁ l₁ : Preterm}
    (hl₁ : LHasType ctx l₁ levelSortIdx) (hα : LAlphaEqUnder ctx ρ a₁ (mkUniv l₁)) :
    a₁ = mkUniv l₁ := by
  generalize heq : mkUniv l₁ = e at hα
  cases hα with
  | bvar | rvar => simp [mkUniv, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig hl1 _ _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_univ] at hsig; cases hsig
      rcases args₁ with _ | ⟨l₁', _ | _⟩ <;> simp at hl1
      have hαl : LAlphaEqUnder ctx ρ l₁' l₁ := by
        simpa using hreg 0 levelSortIdx ∅ l₁' l₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hEq := (alphaEqUnder_eq_of_atomic hwf (by decide) hl₁ (alphaEqUnder_symm hαl)).symm
      subst hEq; rfl

theorem alphaEq_const_left_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ : List (Nat × Nat)} {a₁ c xs : Preterm}
    (hc : LHasType ctx c nameSortIdx) (hxs : LHasType ctx xs levelsSortIdx)
    (hα : LAlphaEqUnder ctx ρ a₁ (mkConst c xs)) :
    a₁ = mkConst c xs := by
  generalize heq : mkConst c xs = e at hα
  cases hα with
  | bvar | rvar => simp [mkConst, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig hl1 _ _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_const] at hsig; cases hsig
      rcases args₁ with _ | ⟨c', _ | ⟨xs', _ | _⟩⟩ <;> simp at hl1
      have hαc : LAlphaEqUnder ctx ρ c' c := by
        simpa using hreg 0 nameSortIdx ∅ c' c [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαxs : LAlphaEqUnder ctx ρ xs' xs := by
        simpa using hreg 1 levelsSortIdx ∅ xs' xs [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hEqc := (alphaEqUnder_eq_of_atomic hwf (by decide) hc (alphaEqUnder_symm hαc)).symm
      have hEqxs := (alphaEqUnder_eq_of_atomic hwf (by decide) hxs (alphaEqUnder_symm hαxs)).symm
      subst hEqc; subst hEqxs; rfl

theorem alphaEq_app_left_inv {ctx : Context} {ρ : List (Nat × Nat)} {a₁ f₁ u₁ : Preterm}
    (hα : LAlphaEqUnder ctx ρ a₁ (mkApp f₁ u₁)) :
    ∃ f₀ u₀, a₁ = mkApp f₀ u₀ ∧ LAlphaEqUnder ctx ρ f₀ f₁ ∧ LAlphaEqUnder ctx ρ u₀ u₁ := by
  generalize heq : mkApp f₁ u₁ = e at hα
  cases hα with
  | bvar | rvar => simp [mkApp, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig hl1 _ _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_app] at hsig; cases hsig
      rcases args₁ with _ | ⟨f₀, _ | ⟨u₀, _ | _⟩⟩ <;> simp at hl1
      refine ⟨f₀, u₀, rfl, ?_, ?_⟩
      · simpa using hreg 0 exprSortIdx ∅ f₀ f₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      · simpa using hreg 1 exprSortIdx ∅ u₀ u₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])

theorem alphaEq_lam_left_inv {ctx : Context} {ρ : List (Nat × Nat)}
    {a₁ A₁ b₁ : Preterm} {x : Nat} (hα : LAlphaEqUnder ctx ρ a₁ (mkLam (.var x) A₁ b₁)) :
    ∃ x₀ A₀ b₀, a₁ = mkLam (.var x₀) A₀ b₀ ∧ ctx[x₀]? = some (.bound exprSortIdx) ∧
      LAlphaEqUnder ctx ρ A₀ A₁ ∧ LAlphaEqUnder ctx ((x₀, x) :: ρ) b₀ b₁ := by
  generalize heq : mkLam (.var x) A₁ b₁ = e at hα
  cases hα with
  | bvar | rvar => simp [mkLam, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig hl1 _ hbd hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_lam] at hsig; cases hsig
      obtain ⟨x₀, x', hx0, hx', hcx0, _⟩ := hbd 0 exprSortIdx rfl
      rcases args₁ with _ | ⟨a10, _ | ⟨A₀, _ | ⟨b₀, _ | _⟩⟩⟩ <;> simp at hl1
      simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx0 hx'
      subst hx0; subst hx'
      refine ⟨x₀, A₀, b₀, rfl, hcx0, ?_, ?_⟩
      · simpa using hreg 1 exprSortIdx ∅ A₀ A₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      · simpa using hreg 2 exprSortIdx {0} b₀ b₁ [(x₀, x)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)

theorem alphaEq_pi_left_inv {ctx : Context} {ρ : List (Nat × Nat)}
    {a₁ A₁ b₁ : Preterm} {x : Nat} (hα : LAlphaEqUnder ctx ρ a₁ (mkPi (.var x) A₁ b₁)) :
    ∃ x₀ A₀ b₀, a₁ = mkPi (.var x₀) A₀ b₀ ∧ ctx[x₀]? = some (.bound exprSortIdx) ∧
      LAlphaEqUnder ctx ρ A₀ A₁ ∧ LAlphaEqUnder ctx ((x₀, x) :: ρ) b₀ b₁ := by
  generalize heq : mkPi (.var x) A₁ b₁ = e at hα
  cases hα with
  | bvar | rvar => simp [mkPi, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig hl1 _ hbd hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_pi] at hsig; cases hsig
      obtain ⟨x₀, x', hx0, hx', hcx0, _⟩ := hbd 0 exprSortIdx rfl
      rcases args₁ with _ | ⟨a10, _ | ⟨A₀, _ | ⟨b₀, _ | _⟩⟩⟩ <;> simp at hl1
      simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx0 hx'
      subst hx0; subst hx'
      refine ⟨x₀, A₀, b₀, rfl, hcx0, ?_, ?_⟩
      · simpa using hreg 1 exprSortIdx ∅ A₀ A₁ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      · simpa using hreg 2 exprSortIdx {0} b₀ b₁ [(x₀, x)] rfl rfl rfl (by rw [boundDeps_lam]; rfl)

/-- Transport `InstExprW` across left-hand alpha-equivalence, computably in `Type`. -/
def InstExprW.alpha_left {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ₁ ρ₂ ρ : List (Nat × Nat)} {a₁ a₂ b : Preterm}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k)
    (hα : LAlphaEqUnder ctx ρ₁ a₁ a₂) :
    InstExprW ctx hyps ls ρ₂ a₂ b → InstExprW ctx hyps ls ρ a₁ b
  | .var hi hj hlp =>
      match a₁, hα with
      | .var i₀, hα =>
          have h := alphaEq_var_left_inv hi hα
          have ⟨hci₀, hlp1⟩ : ctx[i₀]? = some (.bound exprSortIdx) ∧ lookupPair ρ₁ i₀ _ := by
            obtain ⟨i', hEq, hci', hlp1⟩ := h; cases hEq; exact ⟨hci', hlp1⟩
          .var hci₀ hj (hcomp _ _ _ hlp1 hlp)
      | .term _, hα => False.elim (by obtain ⟨_, hEq, _⟩ := alphaEq_var_left_inv hi hα; cases hEq)
      | .app _ _, hα => False.elim (by obtain ⟨_, hEq, _⟩ := alphaEq_var_left_inv hi hα; cases hEq)
  | .univ hl₁ hl₂ w =>
      have hEq : a₁ = mkUniv _ := alphaEq_univ_left_inv hwf hl₁ hα
      hEq ▸ .univ hl₁ hl₂ w
  | .const hc hxs hys w =>
      have hEq : a₁ = mkConst _ _ := alphaEq_const_left_inv hwf hc hxs hα
      hEq ▸ .const hc hxs hys w
  | .app hf hu =>
      match a₁, hα with
      | .app (.app (.term tid) f₀) u₀, hα =>
          have h := alphaEq_app_left_inv hα
          have htid : tid = appTermIdx := by
            obtain ⟨_, _, hEq, _, _⟩ := h
            simp only [mkApp, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq] at hEq
            exact hEq.1.1
          have ⟨hαf, hαu⟩ : LAlphaEqUnder ctx ρ₁ f₀ _ ∧ LAlphaEqUnder ctx ρ₁ u₀ _ := by
            obtain ⟨f', u', hEq, hf', hu'⟩ := h
            simp only [mkApp, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq] at hEq
            rcases hEq with ⟨⟨_, rfl⟩, rfl⟩; exact ⟨hf', hu'⟩
          htid ▸ .app (hf.alpha_left hwf hcomp hαf) (hu.alpha_left hwf hcomp hαu)
      | .var _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.app (.app _ _) _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv hα; simp [mkApp, Preterm.applyArgs] at hEq)
  | .lam _ hy hA hb =>
      match a₁, hα with
      | .app (.app (.app (.term tid) (.var x₀)) A₀) b₀, hα =>
          have h := alphaEq_lam_left_inv hα
          have htid : tid = lamTermIdx := by
            obtain ⟨_, _, _, hEq, _⟩ := h
            simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            exact hEq.1.1.1
          have ⟨hcx₀, hαA, hαb⟩ :
              ctx[x₀]? = some (.bound exprSortIdx) ∧
              LAlphaEqUnder ctx ρ₁ A₀ _ ∧ LAlphaEqUnder ctx ((x₀, _) :: ρ₁) b₀ _ := by
            obtain ⟨x', A', b', hEq, hcx', hαA', hαb'⟩ := h
            simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            rcases hEq with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩; exact ⟨hcx', hαA', hαb'⟩
          htid ▸ .lam hcx₀ hy (hA.alpha_left hwf hcomp hαA)
            (hb.alpha_left hwf (lookupPair_comp_cons hcomp) hαb)
      | .var _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.term _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.var _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.term _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.app _ _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.app _ _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv hα; simp [mkLam, Preterm.applyArgs] at hEq)
  | .pi _ hy hA hb =>
      match a₁, hα with
      | .app (.app (.app (.term tid) (.var x₀)) A₀) b₀, hα =>
          have h := alphaEq_pi_left_inv hα
          have htid : tid = piTermIdx := by
            obtain ⟨_, _, _, hEq, _⟩ := h
            simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            exact hEq.1.1.1
          have ⟨hcx₀, hαA, hαb⟩ :
              ctx[x₀]? = some (.bound exprSortIdx) ∧
              LAlphaEqUnder ctx ρ₁ A₀ _ ∧ LAlphaEqUnder ctx ((x₀, _) :: ρ₁) b₀ _ := by
            obtain ⟨x', A', b', hEq, hcx', hαA', hαb'⟩ := h
            simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            rcases hEq with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩; exact ⟨hcx', hαA', hαb'⟩
          htid ▸ .pi hcx₀ hy (hA.alpha_left hwf hcomp hαA)
            (hb.alpha_left hwf (lookupPair_comp_cons hcomp) hαb)
      | .var _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.term _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.var _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.term _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.app _ _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.app _ _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv hα; simp [mkPi, Preterm.applyArgs] at hEq)

/-- Transport `InstExprW` across right-hand alpha-equivalence, computably in `Type`. -/
def InstExprW.alpha_right {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ρ₁ ρ₂ ρ : List (Nat × Nat)} {a b₁ b₂ : Preterm}
    (hcomp : ∀ i j k, lookupPair ρ₁ i j → lookupPair ρ₂ j k → lookupPair ρ i k)
    (hie : InstExprW ctx hyps ls ρ₁ a b₁)
    (hα : LAlphaEqUnder ctx ρ₂ b₁ b₂) : InstExprW ctx hyps ls ρ a b₂ :=
  match hie with
  | .var hi hj hlp =>
      match b₂, hα with
      | .var j₀, hα =>
          have h := alphaEq_var_right_inv hj hα
          have ⟨hcj₀, hlp2⟩ : ctx[j₀]? = some (.bound exprSortIdx) ∧ lookupPair ρ₂ _ j₀ := by
            obtain ⟨j', hEq, hcj', hlp2⟩ := h; cases hEq; exact ⟨hcj', hlp2⟩
          .var hi hcj₀ (hcomp _ _ _ hlp hlp2)
      | .term _, hα => False.elim (by obtain ⟨_, hEq, _⟩ := alphaEq_var_right_inv hj hα; cases hEq)
      | .app _ _, hα => False.elim (by obtain ⟨_, hEq, _⟩ := alphaEq_var_right_inv hj hα; cases hEq)
  | .univ hl₁ hl₂ w =>
      have hEq : b₂ = mkUniv _ := alphaEq_univ_left_inv hwf hl₂ (alphaEqUnder_symm hα)
      hEq ▸ .univ hl₁ hl₂ w
  | .const hc hxs hys w =>
      have hEq : b₂ = mkConst _ _ := alphaEq_const_left_inv hwf hc hys (alphaEqUnder_symm hα)
      hEq ▸ .const hc hxs hys w
  | .app hf hu =>
      match b₂, hα with
      | .app (.app (.term tid) f₃) u₃, hα =>
          have h := alphaEq_app_left_inv (alphaEqUnder_symm hα)
          have htid : tid = appTermIdx := by
            obtain ⟨_, _, hEq, _, _⟩ := h
            simp only [mkApp, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq] at hEq
            exact hEq.1.1
          have ⟨hαf, hαu⟩ : LAlphaEqUnder ctx ρ₂ _ f₃ ∧ LAlphaEqUnder ctx ρ₂ _ u₃ := by
            obtain ⟨f', u', hEq, hf', hu'⟩ := h
            simp only [mkApp, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq] at hEq
            rcases hEq with ⟨⟨_, rfl⟩, rfl⟩
            exact ⟨by simpa using alphaEqUnder_symm hf', by simpa using alphaEqUnder_symm hu'⟩
          htid ▸ .app (hf.alpha_right hwf hcomp hαf) (hu.alpha_right hwf hcomp hαu)
      | .var _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
      | .app (.app (.app _ _) _) _, hα => False.elim (by obtain ⟨_, _, hEq, _⟩ := alphaEq_app_left_inv (alphaEqUnder_symm hα); simp [mkApp, Preterm.applyArgs] at hEq)
  | .lam hx _ hA hb =>
      match b₂, hα with
      | .app (.app (.app (.term tid) (.var z)) A₃) b₃, hα =>
          have h := alphaEq_lam_left_inv (alphaEqUnder_symm hα)
          have htid : tid = lamTermIdx := by
            obtain ⟨_, _, _, hEq, _⟩ := h
            simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            exact hEq.1.1.1
          have ⟨hcz, hαA, hαb⟩ :
              ctx[z]? = some (.bound exprSortIdx) ∧
              LAlphaEqUnder ctx ρ₂ _ A₃ ∧ LAlphaEqUnder ctx ((_, z) :: ρ₂) _ b₃ := by
            obtain ⟨z', A', b', hEq, hcz', hαA', hαb'⟩ := h
            simp only [mkLam, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            rcases hEq with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
            exact ⟨hcz', by simpa using alphaEqUnder_symm hαA',
              by simpa [List.map] using alphaEqUnder_symm hαb'⟩
          htid ▸ .lam hx hcz (hA.alpha_right hwf hcomp hαA)
            (hb.alpha_right hwf (lookupPair_comp_cons hcomp) hαb)
      | .var _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.term _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.var _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.term _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.app _ _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.app _ _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_lam_left_inv (alphaEqUnder_symm hα); simp [mkLam, Preterm.applyArgs] at hEq)
  | .pi hx _ hA hb =>
      match b₂, hα with
      | .app (.app (.app (.term tid) (.var z)) A₃) b₃, hα =>
          have h := alphaEq_pi_left_inv (alphaEqUnder_symm hα)
          have htid : tid = piTermIdx := by
            obtain ⟨_, _, _, hEq, _⟩ := h
            simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            exact hEq.1.1.1
          have ⟨hcz, hαA, hαb⟩ :
              ctx[z]? = some (.bound exprSortIdx) ∧
              LAlphaEqUnder ctx ρ₂ _ A₃ ∧ LAlphaEqUnder ctx ((_, z) :: ρ₂) _ b₃ := by
            obtain ⟨z', A', b', hEq, hcz', hαA', hαb'⟩ := h
            simp only [mkPi, Preterm.applyArgs, Preterm.app.injEq, Preterm.term.injEq, Preterm.var.injEq] at hEq
            rcases hEq with ⟨⟨⟨_, rfl⟩, rfl⟩, rfl⟩
            exact ⟨hcz', by simpa using alphaEqUnder_symm hαA',
              by simpa [List.map] using alphaEqUnder_symm hαb'⟩
          htid ▸ .pi hx hcz (hA.alpha_right hwf hcomp hαA)
            (hb.alpha_right hwf (lookupPair_comp_cons hcomp) hαb)
      | .var _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .term _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.var _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.term _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.var _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.term _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.var _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.term _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.term _) (.app _ _)) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)
      | .app (.app (.app (.app _ _) _) _) _, hα => False.elim (by obtain ⟨_, _, _, hEq, _⟩ := alphaEq_pi_left_inv (alphaEqUnder_symm hα); simp [mkPi, Preterm.applyArgs] at hEq)

/-- Constructive realization of `InstExprW` into a checked `instExpr` proof when `InstReady ctx a`. -/
def InstExprW.realize {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    (hls : LHasType ctx ls levelsSortIdx) :
    {ρ : List (Nat × Nat)} → {a b : Preterm} →
    InstExprW ctx hyps ls ρ a b → InstReady ctx a →
    Σ b' : Preterm,
      PLift (LHasType ctx b' exprSortIdx ∧ LAlphaEqUnder ctx ρ b' b ∧
        (∀ v, ctx[v]? = some (.bound exprSortIdx) → Preterm.Occurs v b' → Preterm.Occurs v a)) ×
      CheckedW ctx hyps (mkInstExpr ls a b')
  | _, _, _, @InstExprW.var _ _ _ _ i j hi hj hlp, _ =>
      Sigma.mk (.var i)
        (⟨.var hi, .bvar hi hj hlp, fun _ _ hoc => hoc⟩,
         Sigma.mk 0 (Sigma.mk (.theoremApp instVarAxIdx [.var i, ls] [])
           ⟨by simpa [extCtx_zero] using check_instVar hwf hg hi hls⟩))
  | _, _, _, @InstExprW.univ _ _ _ _ l₁ l₂ hl₁ hl₂ w, _ =>
      Sigma.mk (mkUniv l₂)
        (⟨hasType_mkUniv hl₂,
          by
            refine .term td_univ rfl rfl (fun p _ hp => by rcases p with _ | p <;> simp at hp) ?_
            intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
            rcases p with _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs
              simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hl₂
            · simp at hp,
          fun v hv hoc => by
            cases hoc with
            | function hf => cases hf
            | argument hl => exact absurd hl (atomic_not_occurs_bound hwf (by decide) hl₂ hv)⟩,
         Sigma.mk w.1 (Sigma.mk (.theoremApp instSortAxIdx [ls, l₁, l₂] [w.2.1])
           ⟨check_instSort (hls.weakenContext _) (hl₁.weakenContext _) (hl₂.weakenContext _)
             w.2.2.down⟩))
  | _, _, _, @InstExprW.const _ _ _ _ c xs ys hc hxs hys w, _ =>
      Sigma.mk (mkConst c ys)
        (⟨hasType_mkConst hc hys,
          by
            refine .term td_const rfl rfl (fun p _ hp => by rcases p with _ | _ | p <;> simp at hp) ?_
            intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
            rcases p with _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs
              simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hc
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs
              simpa using alphaEqUnder_refl_of_atomic hwf hg (by decide) hys
            · simp at hp,
          fun v hv hoc => by
            cases hoc with
            | function hf =>
                cases hf with
                | function h0 => cases h0
                | argument hc' => exact absurd hc' (atomic_not_occurs_bound hwf (by decide) hc hv)
            | argument hys' => exact absurd hys' (atomic_not_occurs_bound hwf (by decide) hys hv)⟩,
         Sigma.mk w.1 (Sigma.mk (.theoremApp instConstAxIdx [ls, c, xs, ys] [w.2.1])
           ⟨check_instConst (hls.weakenContext _) (hc.weakenContext _)
             (hxs.weakenContext _) (hys.weakenContext _) w.2.2.down⟩))
  | _, _, _, @InstExprW.app _ _ _ _ f₁ _ a₁ _ hf ha, hr =>
      have ⟨hrf, hra⟩ : InstReady ctx f₁ ∧ InstReady ctx a₁ := by cases hr; exact ⟨‹_›, ‹_›⟩
      let rf := hf.realize hwf hg hls hrf
      let ra := ha.realize hwf hg hls hra
      let k := max rf.2.2.1 ra.2.2.1
      Sigma.mk (mkApp rf.1 ra.1)
        (⟨hasType_mkApp rf.2.1.down.1 ra.2.1.down.1,
          by
            refine .term td_app rfl rfl (fun p _ hp => by rcases p with _ | _ | p <;> simp at hp) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using rf.2.1.down.2.1
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using ra.2.1.down.2.1
            · simp at hp,
          fun v hv hoc => by
            cases hoc with
            | function hf0 =>
                cases hf0 with
                | function h0 => cases h0
                | argument hf1 => exact .function (.argument (rf.2.1.down.2.2 v hv hf1))
            | argument ha1 => exact .argument (ra.2.1.down.2.2 v hv ha1)⟩,
         Sigma.mk k (Sigma.mk (.theoremApp instAppAxIdx [ls, f₁, rf.1, a₁, ra.1] [rf.2.2.2.1, ra.2.2.2.1])
           ⟨check_instApp (hls.weakenContext _) (hrf.hasType.weakenContext _)
             (rf.2.1.down.1.weakenContext _) (hra.hasType.weakenContext _)
             (ra.2.1.down.1.weakenContext _)
             (extCtx_lchecks_mono (Nat.le_max_left _ _) rf.2.2.2.2.down)
             (extCtx_lchecks_mono (Nat.le_max_right _ _) ra.2.2.2.2.down)⟩))
  | _, _, _, @InstExprW.lam _ _ _ _ x y A₁ _ b₁ _ hx hy hA hb, hr =>
      have ⟨hnxA, hrA, hrb⟩ : ¬ Preterm.Occurs x A₁ ∧ InstReady ctx A₁ ∧ InstReady ctx b₁ := by
        cases hr; exact ⟨‹_›, ‹_›, ‹_›⟩
      let rA := hA.realize hwf hg hls hrA
      let rb := hb.realize hwf hg hls hrb
      let k := max rA.2.2.1 rb.2.2.1
      have hnxA' : ¬ Preterm.Occurs x rA.1 := fun hoc => hnxA (rA.2.1.down.2.2 x hx hoc)
      have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
      have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
        rw [extCtx_getElem?_lt hxlt]; exact hx
      Sigma.mk (mkLam (.var x) rA.1 rb.1)
        (⟨hasType_mkLam hx rA.2.1.down.1 rb.2.1.down.1,
          by
            refine .term td_lam rfl rfl (fun p _ hp => by
              rcases p with _ | _ | _ | p <;> simp at hp
              subst hp; exact ⟨x, y, rfl, rfl, hx, hy⟩) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using rA.2.1.down.2.1
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [(x, y)] := by
                rw [boundDeps_lam] at hext; simp [extractBoundPairs] at hext; exact hext.symm
              subst hpairs; simpa using rb.2.1.down.2.1
            · simp at hp,
          fun v hv hoc => by
            cases hoc with
            | function hf0 =>
                cases hf0 with
                | function hf1 =>
                    cases hf1 with
                    | function h0 => cases h0
                    | argument hx0 => exact .function (.function (.argument hx0))
                | argument hA1 => exact .function (.argument (rA.2.1.down.2.2 v hv hA1))
            | argument hb1 => exact .argument (rb.2.1.down.2.2 v hv hb1)⟩,
         Sigma.mk k (Sigma.mk
           (.theoremApp instLamAxIdx [.var x, ls, A₁, rA.1, b₁, rb.1] [rA.2.2.2.1, rb.2.2.2.1])
           ⟨check_instLam (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxK
             (hls.weakenContext _) (hrA.hasType.weakenContext _) (rA.2.1.down.1.weakenContext _)
             (hrb.hasType.weakenContext _) (rb.2.1.down.1.weakenContext _) hnxA hnxA'
             (extCtx_lchecks_mono (Nat.le_max_left _ _) rA.2.2.2.2.down)
             (extCtx_lchecks_mono (Nat.le_max_right _ _) rb.2.2.2.2.down)⟩))
  | _, _, _, @InstExprW.pi _ _ _ _ x y A₁ _ b₁ _ hx hy hA hb, hr =>
      have ⟨hnxA, hrA, hrb⟩ : ¬ Preterm.Occurs x A₁ ∧ InstReady ctx A₁ ∧ InstReady ctx b₁ := by
        cases hr; exact ⟨‹_›, ‹_›, ‹_›⟩
      let rA := hA.realize hwf hg hls hrA
      let rb := hb.realize hwf hg hls hrb
      let k := max rA.2.2.1 rb.2.2.1
      have hnxA' : ¬ Preterm.Occurs x rA.1 := fun hoc => hnxA (rA.2.1.down.2.2 x hx hoc)
      have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
      have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
        rw [extCtx_getElem?_lt hxlt]; exact hx
      Sigma.mk (mkPi (.var x) rA.1 rb.1)
        (⟨hasType_mkPi hx rA.2.1.down.1 rb.2.1.down.1,
          by
            refine .term td_pi rfl rfl (fun p _ hp => by
              rcases p with _ | _ | _ | p <;> simp at hp
              subst hp; exact ⟨x, y, rfl, rfl, hx, hy⟩) ?_
            intro p s deps u₁ u₂ pairs hp hu1 hu2 hext
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [] := by
                simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
              subst hpairs; simpa using rA.2.1.down.2.1
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Binder.regular.injEq] at hp hu1 hu2
              obtain ⟨rfl, rfl⟩ := hp; subst hu1; subst hu2
              have hpairs : pairs = [(x, y)] := by
                rw [boundDeps_lam] at hext; simp [extractBoundPairs] at hext; exact hext.symm
              subst hpairs; simpa using rb.2.1.down.2.1
            · simp at hp,
          fun v hv hoc => by
            cases hoc with
            | function hf0 =>
                cases hf0 with
                | function hf1 =>
                    cases hf1 with
                    | function h0 => cases h0
                    | argument hx0 => exact .function (.function (.argument hx0))
                | argument hA1 => exact .function (.argument (rA.2.1.down.2.2 v hv hA1))
            | argument hb1 => exact .argument (rb.2.1.down.2.2 v hv hb1)⟩,
         Sigma.mk k (Sigma.mk
           (.theoremApp instPiAxIdx [.var x, ls, A₁, rA.1, b₁, rb.1] [rA.2.2.2.1, rb.2.2.2.1])
           ⟨check_instPi (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxK
             (hls.weakenContext _) (hrA.hasType.weakenContext _) (rA.2.1.down.1.weakenContext _)
             (hrb.hasType.weakenContext _) (rb.2.1.down.1.weakenContext _) hnxA hnxA'
             (extCtx_lchecks_mono (Nat.le_max_left _ _) rA.2.2.2.2.down)
             (extCtx_lchecks_mono (Nat.le_max_right _ _) rb.2.2.2.2.down)⟩))

/-! ## Section 3: `ElimWitness` and constructive `AlphaDeriv` elimination -/

/-- `Type`-valued structural witness carried by every `AlphaDeriv` node on `leanAlphaTheory`. -/
inductive ElimPayload (ctx₀ ctx : Context) (hyps : List Preterm) : Preterm → Type where
  | atomic {c : Preterm} (hhead : isAtomicClaimHead c = true) (w : CheckedW ctx hyps c) :
      ElimPayload ctx₀ ctx hyps c
  | instExpr {ls a b : Preterm} (w : InstExprW ctx hyps ls [] a b) :
      ElimPayload ctx₀ ctx hyps (mkInstExpr ls a b)
  | subst {x : Nat} {a b r : Preterm} (h : SubstRel x a b r) :
      ElimPayload ctx₀ ctx hyps (mkSubst (.var x) a b r)
  | has {E name k A : Preterm} (A₀ : Preterm) (idx : Nat) (hlt : idx < hyps.length)
      (h : PLift (InstReady ctx₀ A₀ ∧ LAlphaEq ctx A₀ A ∧ hyps[idx]'hlt = mkHas E name k A₀)) :
      ElimPayload ctx₀ ctx hyps (mkHas E name k A)
  | equation {E k a b T : Preterm} (a₀ b₀ T₀ : Preterm) (idx : Nat) (hlt : idx < hyps.length)
      (h : PLift (InstReady ctx₀ a₀ ∧ InstReady ctx₀ b₀ ∧ InstReady ctx₀ T₀ ∧
        LAlphaEq ctx a₀ a ∧ LAlphaEq ctx b₀ b ∧ LAlphaEq ctx T₀ T ∧
        hyps[idx]'hlt = mkEquation E k a₀ b₀ T₀)) :
      ElimPayload ctx₀ ctx hyps (mkEquation E k a b T)
  | lookup {G x A : Preterm} (M : Nat) (hM : ctx.length ≤ M)
      (run : ∀ base ≥ M, CheckedW ctx hyps
        (mkLookup (canonAt base [] G) (canonAt base [] x) (canonAt base [] A))) :
      ElimPayload ctx₀ ctx hyps (mkLookup G x A)
  | eq {E n G a b A : Preterm} (M : Nat) (hM : ctx.length ≤ M)
      (run : ∀ base ≥ M, CheckedW ctx hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A))) :
      ElimPayload ctx₀ ctx hyps (mkEq E n G a b A)
  | alpha {a b : Preterm} (h : CanonEq a b) :
      ElimPayload ctx₀ ctx hyps (mkAlpha a b)

/-- Paired well-typedness and constructive `ElimPayload` witness. -/
structure ElimWitness (ctx₀ ctx : Context) (hyps : List Preterm) (c : Preterm) : Type where
  typed : LHasType ctx c claimSortIdx
  payload : ElimPayload ctx₀ ctx hyps c

/-- `Type`-valued list of `ElimWitness`es aligned with `inst.hypotheses`. -/
inductive ElimList (ctx₀ ctx : Context) (hyps : List Preterm) : List Preterm → Type where
  | nil : ElimList ctx₀ ctx hyps []
  | cons {e : Preterm} {es : List Preterm} :
      ElimWitness ctx₀ ctx hyps e → ElimList ctx₀ ctx hyps es → ElimList ctx₀ ctx hyps (e :: es)

theorem atomic_head_ne_nonAtomic {tid : Nat} {args : List Preterm}
    (hge : 38 ≤ tid) (hhead : isAtomicClaimHead (Preterm.applyArgs (.term tid) args) = true) :
    False := by
  rw [isAtomicClaimHead, headTermIdx_applyArgs] at hhead
  simp at hhead; omega

theorem applyArgs_head_ne {t₁ t₂ : Nat} {xs₁ xs₂ : List Preterm}
    (hne : t₁ ≠ t₂) (hEq : Preterm.applyArgs (.term t₁) xs₁ = Preterm.applyArgs (.term t₂) xs₂) :
    False :=
  hne (applyArgs_term_inj hEq).1

def ElimWitness.asAtomic {ctx₀ ctx : Context} {hyps : List Preterm} {c : Preterm}
    (w : ElimWitness ctx₀ ctx hyps c) (hhead : isAtomicClaimHead c = true) :
    CheckedW ctx hyps c :=
  match w.payload with
  | .atomic _ cw => cw
  | .instExpr _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .subst _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .has _ _ _ _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .equation _ _ _ _ _ _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .lookup _ _ _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .eq _ _ _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)
  | .alpha _ => False.elim (atomic_head_ne_nonAtomic (by decide) hhead)

def ElimWitness.asInstExpr {ctx₀ ctx : Context} {hyps : List Preterm} {ls a b : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkInstExpr ls a b)) :
    InstExprW ctx hyps ls [] a b :=
  match h : mkInstExpr ls a b, w.payload with
  | _, @ElimPayload.instExpr _ _ _ ls' a' b' iw =>
      have ⟨h1, h2, h3⟩ : ls' = ls ∧ a' = a ∧ b' = b := by
        obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
        exact ⟨hargs.1.symm, hargs.2.1.symm, hargs.2.2.symm⟩
      h1 ▸ h2 ▸ h3 ▸ iw
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

theorem ElimWitness.asSubst {ctx₀ ctx : Context} {hyps : List Preterm} {x : Nat} {a b r : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkSubst (.var x) a b r)) :
    SubstRel x a b r :=
  match h : mkSubst (.var x) a b r, w.payload with
  | _, .subst hsr => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
      rcases hargs with ⟨rfl, rfl, rfl, rfl⟩; exact hsr
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

def ElimWitness.asHas {ctx₀ ctx : Context} {hyps : List Preterm} {E name k A : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkHas E name k A)) :
    Σ (A₀ : Preterm) (idx : Nat),
      PLift (∃ hlt : idx < hyps.length,
        InstReady ctx₀ A₀ ∧ LAlphaEq ctx A₀ A ∧ hyps[idx]'hlt = mkHas E name k A₀) :=
  match h : mkHas E name k A, w.payload with
  | _, .has A₀ idx hlt hp =>
      Sigma.mk A₀ (Sigma.mk idx ⟨⟨hlt, by
        obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
        rcases hargs with ⟨rfl, rfl, rfl, rfl⟩; exact hp.down⟩⟩)
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

def ElimWitness.asEquation {ctx₀ ctx : Context} {hyps : List Preterm} {E k a b T : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkEquation E k a b T)) :
    Σ (a₀ b₀ T₀ : Preterm) (idx : Nat),
      PLift (∃ hlt : idx < hyps.length,
        InstReady ctx₀ a₀ ∧ InstReady ctx₀ b₀ ∧ InstReady ctx₀ T₀ ∧
        LAlphaEq ctx a₀ a ∧ LAlphaEq ctx b₀ b ∧ LAlphaEq ctx T₀ T ∧
        hyps[idx]'hlt = mkEquation E k a₀ b₀ T₀) :=
  match h : mkEquation E k a b T, w.payload with
  | _, .equation a₀ b₀ T₀ idx hlt hp =>
      Sigma.mk a₀ (Sigma.mk b₀ (Sigma.mk T₀ (Sigma.mk idx ⟨⟨hlt, by
        obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
        rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl⟩; exact hp.down⟩⟩)))
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

def ElimWitness.asLookup {ctx₀ ctx : Context} {hyps : List Preterm} {G x A : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkLookup G x A)) :
    Σ (M : Nat), PLift (ctx.length ≤ M) ×
      (∀ base ≥ M, CheckedW ctx hyps
        (mkLookup (canonAt base [] G) (canonAt base [] x) (canonAt base [] A))) :=
  match h : mkLookup G x A, w.payload with
  | _, @ElimPayload.lookup _ _ _ G' x' A' M hM run =>
      have ⟨h1, h2, h3⟩ : G' = G ∧ x' = x ∧ A' = A := by
        obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
        exact ⟨hargs.1.symm, hargs.2.1.symm, hargs.2.2.symm⟩
      Sigma.mk M (⟨hM⟩, fun base hbase => h1 ▸ h2 ▸ h3 ▸ run base hbase)
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

def ElimWitness.asEq {ctx₀ ctx : Context} {hyps : List Preterm} {E n G a b A : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkEq E n G a b A)) :
    Σ (M : Nat), PLift (ctx.length ≤ M) ×
      (∀ base ≥ M, CheckedW ctx hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A))) :=
  match h : mkEq E n G a b A, w.payload with
  | _, @ElimPayload.eq _ _ _ E' n' G' a' b' A' M hM run =>
      have ⟨h1, h2, h3, h4, h5, h6⟩ : E' = E ∧ n' = n ∧ G' = G ∧ a' = a ∧ b' = b ∧ A' = A := by
        obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
        exact ⟨hargs.1.symm, hargs.2.1.symm, hargs.2.2.1.symm, hargs.2.2.2.1.symm,
               hargs.2.2.2.2.1.symm, hargs.2.2.2.2.2.symm⟩
      Sigma.mk M (⟨hM⟩, fun base hbase => h1 ▸ h2 ▸ h3 ▸ h4 ▸ h5 ▸ h6 ▸ run base hbase)
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .alpha _ => False.elim (applyArgs_head_ne (by decide) h)

theorem ElimWitness.asAlpha {ctx₀ ctx : Context} {hyps : List Preterm} {a b : Preterm}
    (w : ElimWitness ctx₀ ctx hyps (mkAlpha a b)) :
    CanonEq a b :=
  match h : mkAlpha a b, w.payload with
  | _, .alpha hc => by
      obtain ⟨_, hargs⟩ := applyArgs_term_inj h; simp at hargs
      rcases hargs with ⟨rfl, rfl⟩; exact hc
  | _, .atomic hhead _ => False.elim (atomic_head_ne_nonAtomic (by decide) (h ▸ hhead))
  | _, .instExpr _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .subst _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .has _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .equation _ _ _ _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .lookup _ _ _ => False.elim (applyArgs_head_ne (by decide) h)
  | _, .eq _ _ _ => False.elim (applyArgs_head_ne (by decide) h)

/-- Zero-step dummy peeling on `ElimWitness` (via `extCtx_add`). -/
def ElimWitness.peelDummy {ctx₀ : Context} {m : Nat} {hyps : List Preterm} {c : Preterm}
    (hg₀ : GroundRegular ctx₀)
    (hvb : Preterm.VarsBelow (extCtx ctx₀ m).length c)
    (w : ElimWitness ctx₀ (extCtx ctx₀ (m + 1)) hyps c) :
    ElimWitness ctx₀ (extCtx ctx₀ m) hyps c :=
  have heq1 : extCtx ctx₀ (m + 1) = extCtx (extCtx ctx₀ m) 1 := (extCtx_add ctx₀ m 1).symm
  let w' : ElimWitness ctx₀ (extCtx (extCtx ctx₀ m) 1) hyps c := heq1 ▸ w
  have ht : LHasType (extCtx ctx₀ m) c claimSortIdx := hasType_dropExt w'.typed hvb
  let payload : ElimPayload ctx₀ (extCtx ctx₀ m) hyps c :=
    match w'.payload, hvb with
    | .atomic hhead cw, _ =>
        .atomic hhead (Sigma.mk (1 + cw.1) (Sigma.mk cw.2.1 ⟨by rw [← extCtx_add]; exact cw.2.2.down⟩))
    | .instExpr iw, hvb =>
        .instExpr (iw.peelDummy hvb.1.2 hvb.2)
    | .subst hsr, _ => .subst hsr
    | .has A₀ idx hlt hp, hvb =>
        .has A₀ idx hlt ⟨⟨hp.down.1,
          alphaEqUnder_dropExt (extCtx_groundRegular (extCtx_groundRegular hg₀ m) 1) hp.down.2.1
            (varsBelow_mono (by simp [extCtx]) hp.down.1.hasType.varsBelow) hvb.2,
          hp.down.2.2⟩⟩
    | .equation a₀ b₀ T₀ idx hlt hp, hvb =>
        have hg1 := extCtx_groundRegular (extCtx_groundRegular hg₀ m) 1
        .equation a₀ b₀ T₀ idx hlt ⟨⟨hp.down.1, hp.down.2.1, hp.down.2.2.1,
          alphaEqUnder_dropExt hg1 hp.down.2.2.2.1
            (varsBelow_mono (by simp [extCtx]) hp.down.1.hasType.varsBelow) hvb.1.1.2,
          alphaEqUnder_dropExt hg1 hp.down.2.2.2.2.1
            (varsBelow_mono (by simp [extCtx]) hp.down.2.1.hasType.varsBelow) hvb.1.2,
          alphaEqUnder_dropExt hg1 hp.down.2.2.2.2.2.1
            (varsBelow_mono (by simp [extCtx]) hp.down.2.2.1.hasType.varsBelow) hvb.2,
          hp.down.2.2.2.2.2.2⟩⟩
    | .lookup M hM run, _ =>
        .lookup M (by simp [extCtx] at hM ⊢; omega) (fun base hbase =>
          let r := run base hbase
          Sigma.mk (1 + r.1) (Sigma.mk r.2.1 ⟨by rw [← extCtx_add]; exact r.2.2.down⟩))
    | .eq M hM run, _ =>
        .eq M (by simp [extCtx] at hM ⊢; omega) (fun base hbase =>
          let r := run base hbase
          Sigma.mk (1 + r.1) (Sigma.mk r.2.1 ⟨by rw [← extCtx_add]; exact r.2.2.down⟩))
    | .alpha hc, _ => .alpha hc
  ElimWitness.mk ht payload

/-! Prop-side claim inversion helpers for `ElimWitness.alphaConv`. -/

theorem alphaEq_instExpr_claim_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {ls₁ a₁ b₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkInstExpr ls₁ a₁ b₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkInstExpr ls₁ a₁ b₁) c₂) :
    ∃ a₂ b₂, c₂ = mkInstExpr ls₁ a₂ b₂ ∧ LAlphaEq ctx a₁ a₂ ∧ LAlphaEq ctx b₁ b₂ := by
  generalize heq : mkInstExpr ls₁ a₁ b₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkInstExpr, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_instExpr] at hsig; cases hsig
      rcases args₂ with _ | ⟨ls₂, _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩⟩ <;> simp at hl2
      have hαls : LAlphaEq ctx ls₁ ls₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 levelsSortIdx ∅ ls₁ ls₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαa : LAlphaEq ctx a₁ a₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαb : LAlphaEq ctx b₁ b₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have htls : LHasType ctx ls₁ levelsSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_instExpr] at hf; cases hf
          simp at hs; subst hs; rcases hfa with _ | ⟨h0, _⟩; exact fitsBinder_regular_hasType h0
      have hlsEq := alphaEqUnder_eq_of_atomic hwf (by decide) htls hαls
      subst hlsEq
      exact ⟨a₂, b₂, rfl, hαa, hαb⟩

theorem alphaEq_subst_claim_inv {ctx : Context}
    {x₁ : Nat} {a₁ b₁ r₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkSubst (.var x₁) a₁ b₁ r₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkSubst (.var x₁) a₁ b₁ r₁) c₂) :
    ∃ x₂ a₂ b₂ r₂, c₂ = mkSubst (.var x₂) a₂ b₂ r₂ ∧
      ctx[x₁]? = some (.bound exprSortIdx) ∧ ctx[x₂]? = some (.bound exprSortIdx) ∧
      LAlphaEq ctx a₁ a₂ ∧ LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂ ∧ LAlphaEq ctx r₁ r₂ ∧
      LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx ∧ LHasType ctx r₁ exprSortIdx := by
  generalize heq : mkSubst (.var x₁) a₁ b₁ r₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkSubst, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 hbd hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_subst] at hsig; cases hsig
      obtain ⟨x₁', x₂, hx1', hx2, hcx1, hcx2⟩ := hbd 0 exprSortIdx rfl
      rcases args₂ with _ | ⟨a20, _ | ⟨a₂, _ | ⟨b₂, _ | ⟨r₂, _ | _⟩⟩⟩⟩ <;> simp at hl2
      simp only [List.getElem?_cons_zero, Option.some.injEq, Preterm.var.injEq] at hx1' hx2
      subst hx1'; subst hx2
      have hαa : LAlphaEq ctx a₁ a₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαb : LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂ := by
        simpa using hreg 2 exprSortIdx {0} b₁ b₂ [(x₁, x₂)] rfl rfl rfl (by rw [boundDeps_subst]; rfl)
      have hαr : LAlphaEq ctx r₁ r₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ r₁ r₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨ha1, hb1, hr1⟩ : LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx ∧ LHasType ctx r₁ exprSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_subst] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨_, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _⟩⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2, fitsBinder_regular_hasType h3⟩
      exact ⟨x₂, a₂, b₂, r₂, rfl, hcx1, hcx2, hαa, hαb, hαr, ha1, hb1, hr1⟩

theorem alphaEq_has_claim_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {E₁ name₁ k₁ A₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkHas E₁ name₁ k₁ A₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkHas E₁ name₁ k₁ A₁) c₂) :
    ∃ A₂, c₂ = mkHas E₁ name₁ k₁ A₂ ∧ LAlphaEq ctx A₁ A₂ := by
  generalize heq : mkHas E₁ name₁ k₁ A₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkHas, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_has] at hsig; cases hsig
      rcases args₂ with _ | ⟨E₂, _ | ⟨name₂, _ | ⟨k₂, _ | ⟨A₂, _ | _⟩⟩⟩⟩ <;> simp at hl2
      have hαE : LAlphaEq ctx E₁ E₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαc : LAlphaEq ctx name₁ name₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 nameSortIdx ∅ name₁ name₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαk : LAlphaEq ctx k₁ k₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 2 numSortIdx ∅ k₁ k₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαA : LAlphaEq ctx A₁ A₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨hE1, hc1, hk1⟩ : LHasType ctx E₁ worldSortIdx ∧ LHasType ctx name₁ nameSortIdx ∧ LHasType ctx k₁ numSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_has] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hc1 hαc
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hk1 hαk
      subst_vars; exact ⟨A₂, rfl, hαA⟩

theorem alphaEq_equation_claim_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {E₁ k₁ a₁ b₁ T₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkEquation E₁ k₁ a₁ b₁ T₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkEquation E₁ k₁ a₁ b₁ T₁) c₂) :
    ∃ a₂ b₂ T₂, c₂ = mkEquation E₁ k₁ a₂ b₂ T₂ ∧
      LAlphaEq ctx a₁ a₂ ∧ LAlphaEq ctx b₁ b₂ ∧ LAlphaEq ctx T₁ T₂ := by
  generalize heq : mkEquation E₁ k₁ a₁ b₁ T₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkEquation, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_equation] at hsig; cases hsig
      rcases args₂ with _ | ⟨E₂, _ | ⟨k₂, _ | ⟨a₂, _ | ⟨b₂, _ | ⟨T₂, _ | _⟩⟩⟩⟩⟩ <;> simp at hl2
      have hαE : LAlphaEq ctx E₁ E₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαk : LAlphaEq ctx k₁ k₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 numSortIdx ∅ k₁ k₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαa : LAlphaEq ctx a₁ a₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαb : LAlphaEq ctx b₁ b₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαT : LAlphaEq ctx T₁ T₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 4 exprSortIdx ∅ T₁ T₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨hE1, hk1⟩ : LHasType ctx E₁ worldSortIdx ∧ LHasType ctx k₁ numSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_equation] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hk1 hαk
      subst_vars; exact ⟨a₂, b₂, T₂, rfl, hαa, hαb, hαT⟩

theorem alphaEq_lookup_claim_inv {ctx : Context}
    {G₁ x₁ A₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkLookup G₁ x₁ A₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkLookup G₁ x₁ A₁) c₂) :
    ∃ G₂ x₂ A₂, c₂ = mkLookup G₂ x₂ A₂ ∧
      (∀ d, canonAt d [] G₁ = canonAt d [] G₂) ∧
      (∀ d, canonAt d [] x₁ = canonAt d [] x₂) ∧
      (∀ d, canonAt d [] A₁ = canonAt d [] A₂) := by
  generalize heq : mkLookup G₁ x₁ A₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkLookup, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_lookup] at hsig; cases hsig
      rcases args₂ with _ | ⟨G₂, _ | ⟨x₂, _ | ⟨A₂, _ | _⟩⟩⟩ <;> simp at hl2
      have hαG : LAlphaEq ctx G₁ G₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 scopeSortIdx ∅ G₁ G₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαx : LAlphaEq ctx x₁ x₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ x₁ x₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαA : LAlphaEq ctx A₁ A₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 2 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨hG1, hx1, hA1⟩ : LHasType ctx G₁ scopeSortIdx ∧ LHasType ctx x₁ exprSortIdx ∧ LHasType ctx A₁ exprSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_lookup] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
      exact ⟨G₂, x₂, A₂, rfl,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hG1) hαG,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hx1) hαx,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hA1) hαA⟩

theorem alphaEq_eq_claim_inv {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {E₁ n₁ G₁ a₁ b₁ A₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkEq E₁ n₁ G₁ a₁ b₁ A₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkEq E₁ n₁ G₁ a₁ b₁ A₁) c₂) :
    ∃ G₂ a₂ b₂ A₂, c₂ = mkEq E₁ n₁ G₂ a₂ b₂ A₂ ∧
      (∀ d, canonAt d [] G₁ = canonAt d [] G₂) ∧
      (∀ d, canonAt d [] a₁ = canonAt d [] a₂) ∧
      (∀ d, canonAt d [] b₁ = canonAt d [] b₂) ∧
      (∀ d, canonAt d [] A₁ = canonAt d [] A₂) := by
  generalize heq : mkEq E₁ n₁ G₁ a₁ b₁ A₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkEq, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_eq] at hsig; cases hsig
      rcases args₂ with _ | ⟨E₂, _ | ⟨n₂, _ | ⟨G₂, _ | ⟨a₂, _ | ⟨b₂, _ | ⟨A₂, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hl2
      have hαE : LAlphaEq ctx E₁ E₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 worldSortIdx ∅ E₁ E₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαn : LAlphaEq ctx n₁ n₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 numSortIdx ∅ n₁ n₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαG : LAlphaEq ctx G₁ G₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 2 scopeSortIdx ∅ G₁ G₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαa : LAlphaEq ctx a₁ a₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 3 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαb : LAlphaEq ctx b₁ b₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 4 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαA : LAlphaEq ctx A₁ A₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 5 exprSortIdx ∅ A₁ A₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨hE1, hn1, hG1, ha1, hb1, hA1⟩ :
          LHasType ctx E₁ worldSortIdx ∧ LHasType ctx n₁ numSortIdx ∧ LHasType ctx G₁ scopeSortIdx ∧
          LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx ∧ LHasType ctx A₁ exprSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_eq] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _⟩⟩⟩⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1,
            fitsBinder_regular_hasType h2, fitsBinder_regular_hasType h3,
            fitsBinder_regular_hasType h4, fitsBinder_regular_hasType h5⟩
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hE1 hαE
      have := alphaEqUnder_eq_of_atomic hwf (by decide) hn1 hαn
      subst_vars
      exact ⟨G₂, a₂, b₂, A₂, rfl,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hG1) hαG,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) ha1) hαa,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hb1) hαb,
        fun d => canonAt_eq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hA1) hαA⟩

theorem alphaEq_alpha_claim_inv {ctx : Context}
    {a₁ b₁ c₂ : Preterm}
    (ht₁ : LHasType ctx (mkAlpha a₁ b₁) claimSortIdx)
    (hα : LAlphaEq ctx (mkAlpha a₁ b₁) c₂) :
    ∃ a₂ b₂, c₂ = mkAlpha a₂ b₂ ∧ CanonEq a₁ a₂ ∧ CanonEq b₁ b₂ := by
  generalize heq : mkAlpha a₁ b₁ = e₁ at hα ht₁
  cases hα with
  | bvar | rvar => simp [mkAlpha, Preterm.applyArgs] at heq
  | @term _ tid td args₁ args₂ hsig _ hl2 _ hreg =>
      obtain ⟨rfl, rfl⟩ := applyArgs_term_inj heq
      rw [td_alpha] at hsig; cases hsig
      rcases args₂ with _ | ⟨a₂, _ | ⟨b₂, _ | _⟩⟩ <;> simp at hl2
      have hαa : LAlphaEq ctx a₁ a₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 0 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have hαb : LAlphaEq ctx b₁ b₂ := by
        simpa [LAlphaEq, AlphaEq] using hreg 1 exprSortIdx ∅ b₁ b₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
      have ⟨ha1, hb1⟩ : LHasType ctx a₁ exprSortIdx ∧ LHasType ctx b₁ exprSortIdx := by
        rcases hasType_head_args ht₁ with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_alpha] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
      exact ⟨a₂, b₂, rfl,
        canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) ha1) hαa,
        canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) hb1) hαb⟩

/-- Computable helper: unpack `Preterm.applyArgs (.term tid) args` directly from a `Preterm`. -/
def splitTermArgs : Preterm → Option (Nat × List Preterm)
  | .term tid => some (tid, [])
  | .app f a => (splitTermArgs f).map fun p => (p.1, p.2 ++ [a])
  | .var _ => none

theorem splitTermArgs_applyArgs (tid : Nat) (args : List Preterm) :
    splitTermArgs (Preterm.applyArgs (.term tid) args) = some (tid, args) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
      rw [Preterm.applyArgs_append]; simp [Preterm.applyArgs, splitTermArgs, ih]

theorem applyArgs_of_splitTermArgs {e : Preterm} {tid : Nat} {args : List Preterm}
    (h : splitTermArgs e = some (tid, args)) :
    e = Preterm.applyArgs (.term tid) args := by
  induction e generalizing tid args with
  | var _ => simp [splitTermArgs] at h
  | term t =>
      simp only [splitTermArgs, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; rfl
  | app f a ihf _ =>
      simp only [splitTermArgs, Option.map_eq_some_iff] at h
      obtain ⟨⟨t0, xs⟩, hsp, hEq⟩ := h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      rw [ihf hsp, Preterm.applyArgs_append]; rfl

theorem lchecks_eq {ctx : Context} {hyps : List Preterm} {pf : ProofWitness} {e₁ e₂ : Preterm}
    (h : e₁ = e₂) (hc : LChecks ctx hyps pf e₁) : LChecks ctx hyps pf e₂ :=
  h ▸ hc

/-- Transport `ElimWitness` across syntactic `LAlphaEq`, computably in `Type`. -/
def ElimWitness.alphaConv {ctx₀ ctx : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {c₁ c₂ : Preterm} (hα : LAlphaEq ctx c₁ c₂) (w : ElimWitness ctx₀ ctx hyps c₁) :
    ElimWitness ctx₀ ctx hyps c₂ :=
  have ht2 : LHasType ctx c₂ claimSortIdx := alphaEqUnder_preserves_hasType w.typed hα
  let ⟨ht1, pl⟩ := w
  match c₁, pl, ht1, hα with
  | c₁, .atomic hhead cw, ht1, hα =>
      have hEq : c₁ = c₂ := alphaEqUnder_eq_of_atomic_claim hwf hhead ht1 hα
      ElimWitness.mk ht2 (hEq ▸ .atomic hhead cw)
  | _, @ElimPayload.instExpr _ _ _ ls a b iw, ht1, hα =>
      have hinv := alphaEq_instExpr_claim_inv hwf ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨a₂, b₂, hc2, _, _⟩ := hinv; rw [hc2, mkInstExpr, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 3 then
            match xs, hlen, hsp with
            | [ls₂, a₂, b₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [ls₂, a₂, b₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hlsEq, hαa, hαb⟩ :
                    tid = instExprTermIdx ∧ ls₂ = ls ∧ LAlphaEq ctx a a₂ ∧ LAlphaEq ctx b b₂ := by
                  obtain ⟨a₂', b₂', hc2, ha, hb⟩ := hinv
                  rw [hc2] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl, rfl⟩
                  exact ⟨ht.symm, rfl, ha, hb⟩
                have hc2Eq : c₂ = mkInstExpr ls a₂ b₂ := by rw [hEq, htid, hlsEq]; rfl
                let iw1 := iw.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
                  (fun _ _ _ h1 h2 => Eq.trans h1 h2) (by simpa using alphaEqUnder_symm hαa)
                let iw2 := iw1.alpha_right hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
                  (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαb
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .instExpr iw2)
          else False.elim (by obtain ⟨a₂, b₂, hc2, _, _⟩ := hinv; rw [hc2, mkInstExpr, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.subst _ _ _ x a b r hsr, ht1, hα =>
      have hinv := alphaEq_subst_claim_inv ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨x₂, a₂, b₂, r₂, hc2, _⟩ := hinv; rw [hc2, mkSubst, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 4 then
            match xs, hlen, hsp with
            | [a20, a₂, b₂, r₂], _, hsp =>
                match a20, hsp with
                | .var x₂, hsp =>
                    have hEq : c₂ = Preterm.applyArgs (.term tid) [.var x₂, a₂, b₂, r₂] := applyArgs_of_splitTermArgs hsp
                    have ⟨htid, hsr2⟩ : tid = substTermIdx ∧ SubstRel x₂ a₂ b₂ r₂ := by
                      obtain ⟨x₂', a₂', b₂', r₂', hc2, hcx1, hcx2, hαa, hαb, hαr, ha1, hb1, hr1⟩ := hinv
                      rw [hc2] at hEq
                      obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                      rcases hargs with ⟨rfl, rfl, rfl, rfl⟩
                      exact ⟨ht.symm, substRel_alphaConv hwf hcx1 hcx2
                        (alphaEqUnder_preserves_hasType ha1 hαa)
                        (alphaEqUnder_preserves_hasType hb1 hαb)
                        (noSubst_of_hasType_expr_or_scope (by decide) ha1)
                        (noSubst_of_hasType_expr_or_scope (by decide) hb1)
                        (noSubst_of_hasType_expr_or_scope (by decide) hr1)
                        hαa hαb hαr hsr⟩
                    have hc2Eq : c₂ = mkSubst (.var x₂) a₂ b₂ r₂ := by rw [hEq, htid]; rfl
                    ElimWitness.mk ht2 (hc2Eq.symm ▸ .subst hsr2)
                | .term _, hsp | .app _ _, hsp => False.elim (by
                    obtain ⟨x₂, a₂', b₂', r₂', hc2, _⟩ := hinv
                    rw [hc2, mkSubst, splitTermArgs_applyArgs] at hsp; cases hsp)
          else False.elim (by obtain ⟨x₂, a₂, b₂, r₂, hc2, _⟩ := hinv; rw [hc2, mkSubst, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.has _ _ _ E name k A A₀ idx hlt hp, ht1, hα =>
      have hinv := alphaEq_has_claim_inv hwf ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨A₂, hc2, _⟩ := hinv; rw [hc2, mkHas, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 4 then
            match xs, hlen, hsp with
            | [E₂, name₂, k₂, A₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [E₂, name₂, k₂, A₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hE, hname, hk, hαA⟩ :
                    tid = hasTermIdx ∧ E₂ = E ∧ name₂ = name ∧ k₂ = k ∧ LAlphaEq ctx A A₂ := by
                  obtain ⟨A₂', hc2, hA⟩ := hinv
                  rw [hc2] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl, rfl, rfl⟩
                  exact ⟨ht.symm, rfl, rfl, rfl, hA⟩
                have hc2Eq : c₂ = mkHas E name k A₂ := by rw [hEq, htid, hE, hname, hk]; rfl
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .has A₀ idx hlt ⟨⟨hp.down.1, alphaEq_trans hp.down.2.1 hαA, hp.down.2.2⟩⟩)
          else False.elim (by obtain ⟨A₂, hc2, _⟩ := hinv; rw [hc2, mkHas, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.equation _ _ _ E k a b T a₀ b₀ T₀ idx hlt hp, ht1, hα =>
      have hinv := alphaEq_equation_claim_inv hwf ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨a₂, b₂, T₂, hc2, _⟩ := hinv; rw [hc2, mkEquation, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 5 then
            match xs, hlen, hsp with
            | [E₂, k₂, a₂, b₂, T₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [E₂, k₂, a₂, b₂, T₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hE, hk, hαa, hαb, hαT⟩ :
                    tid = equationTermIdx ∧ E₂ = E ∧ k₂ = k ∧
                    LAlphaEq ctx a a₂ ∧ LAlphaEq ctx b b₂ ∧ LAlphaEq ctx T T₂ := by
                  obtain ⟨a₂', b₂', T₂', hc2, ha, hb, hT⟩ := hinv
                  rw [hc2] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl⟩
                  exact ⟨ht.symm, rfl, rfl, ha, hb, hT⟩
                have hc2Eq : c₂ = mkEquation E k a₂ b₂ T₂ := by rw [hEq, htid, hE, hk]; rfl
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .equation a₀ b₀ T₀ idx hlt ⟨⟨hp.down.1, hp.down.2.1, hp.down.2.2.1,
                  alphaEq_trans hp.down.2.2.2.1 hαa,
                  alphaEq_trans hp.down.2.2.2.2.1 hαb,
                  alphaEq_trans hp.down.2.2.2.2.2.1 hαT,
                  hp.down.2.2.2.2.2.2⟩⟩)
          else False.elim (by obtain ⟨a₂, b₂, T₂, hc2, _⟩ := hinv; rw [hc2, mkEquation, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.lookup _ _ _ G x A M hM run, ht1, hα =>
      have hinv := alphaEq_lookup_claim_inv ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨G₂, x₂, A₂, hc2, _⟩ := hinv; rw [hc2, mkLookup, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 3 then
            match xs, hlen, hsp with
            | [G₂, x₂, A₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [G₂, x₂, A₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hG, hx, hA⟩ :
                    tid = lookupTermIdx ∧
                    (∀ d, canonAt d [] G = canonAt d [] G₂) ∧
                    (∀ d, canonAt d [] x = canonAt d [] x₂) ∧
                    (∀ d, canonAt d [] A = canonAt d [] A₂) := by
                  obtain ⟨G₂', x₂', A₂', hc2, h1, h2, h3⟩ := hinv
                  rw [hc2] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl, rfl⟩
                  exact ⟨ht.symm, h1, h2, h3⟩
                have hc2Eq : c₂ = mkLookup G₂ x₂ A₂ := by rw [hEq, htid]; rfl
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .lookup M hM (fun base hbase =>
                  let r := run base hbase
                  Sigma.mk r.1 (Sigma.mk r.2.1 ⟨by rw [← hG base, ← hx base, ← hA base]; exact r.2.2.down⟩)))
          else False.elim (by obtain ⟨G₂, x₂, A₂, hc2, _⟩ := hinv; rw [hc2, mkLookup, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.eq _ _ _ E n G a b A M hM run, ht1, hα =>
      have hinv := alphaEq_eq_claim_inv hwf ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨G₂, a₂, b₂, A₂, hc2, _⟩ := hinv; rw [hc2, mkEq, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 6 then
            match xs, hlen, hsp with
            | [E₂, n₂, G₂, a₂, b₂, A₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [E₂, n₂, G₂, a₂, b₂, A₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hE, hn, hG, ha, hb, hA⟩ :
                    tid = eqTermIdx ∧ E₂ = E ∧ n₂ = n ∧
                    (∀ d, canonAt d [] G = canonAt d [] G₂) ∧
                    (∀ d, canonAt d [] a = canonAt d [] a₂) ∧
                    (∀ d, canonAt d [] b = canonAt d [] b₂) ∧
                    (∀ d, canonAt d [] A = canonAt d [] A₂) := by
                  obtain ⟨G₂', a₂', b₂', A₂', hc2, h1, h2, h3, h4⟩ := hinv
                  rw [hc2] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
                  exact ⟨ht.symm, rfl, rfl, h1, h2, h3, h4⟩
                have hc2Eq : c₂ = mkEq E n G₂ a₂ b₂ A₂ := by rw [hEq, htid, hE, hn]; rfl
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .eq M hM (fun base hbase =>
                  let r := run base hbase
                  Sigma.mk r.1 (Sigma.mk r.2.1 ⟨by rw [← hG base, ← ha base, ← hb base, ← hA base]; exact r.2.2.down⟩)))
          else False.elim (by obtain ⟨G₂, a₂, b₂, A₂, hc2, _⟩ := hinv; rw [hc2, mkEq, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)
  | _, @ElimPayload.alpha _ _ _ a b hc, ht1, hα =>
      have hinv := alphaEq_alpha_claim_inv ht1 hα
      match hsp : splitTermArgs c₂ with
      | none => False.elim (by obtain ⟨a₂, b₂, hc2, _⟩ := hinv; rw [hc2, mkAlpha, splitTermArgs_applyArgs] at hsp; cases hsp)
      | some (tid, xs) =>
          if hlen : xs.length = 2 then
            match xs, hlen, hsp with
            | [a₂, b₂], _, hsp =>
                have hEq : c₂ = Preterm.applyArgs (.term tid) [a₂, b₂] := applyArgs_of_splitTermArgs hsp
                have ⟨htid, hc2⟩ : tid = alphaTermIdx ∧ CanonEq a₂ b₂ := by
                  obtain ⟨a₂', b₂', hc2', ha, hb⟩ := hinv
                  rw [hc2'] at hEq
                  obtain ⟨ht, hargs⟩ := applyArgs_term_inj hEq; simp at hargs
                  rcases hargs with ⟨rfl, rfl⟩
                  exact ⟨ht.symm, canonEq_trans (canonEq_symm ha) (canonEq_trans hc hb)⟩
                have hc2Eq : c₂ = mkAlpha a₂ b₂ := by rw [hEq, htid]; rfl
                ElimWitness.mk ht2 (hc2Eq.symm ▸ .alpha hc2)
          else False.elim (by obtain ⟨a₂, b₂, hc2, _⟩ := hinv; rw [hc2, mkAlpha, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen rfl)

/-- Combine atomic premise `ElimList` into a single checked `LChecksList` at `extCtx cur K`. -/
def checksListCombine {ctx₀ cur : Context} {hyps : List Preterm} :
    {es : List Preterm} → ElimList ctx₀ cur hyps es →
    (∀ e ∈ es, isAtomicClaimHead e = true) →
    Σ (K : Nat) (ps : List ProofWitness), PLift (LChecksList (extCtx cur K) hyps ps es)
  | [], .nil, _ => Sigma.mk 0 (Sigma.mk [] ⟨.nil⟩)
  | e :: _, .cons w ws, hall =>
      let w1 := w.asAtomic (hall e List.mem_cons_self)
      let r2 := checksListCombine ws (fun x hx => hall x (List.mem_cons_of_mem _ hx))
      let K := max w1.1 r2.1
      Sigma.mk K (Sigma.mk (w1.2.1 :: r2.2.1)
        ⟨.cons (extCtx_lchecks_mono (Nat.le_max_left _ _) w1.2.2.down)
               (extCtx_lchecksList_mono (Nat.le_max_right _ _) r2.2.2.down)⟩)

/-! ### Constructive `elimStepW_*` helpers for `constEq`, `appEq`, `lamEq`, `piEq`, `beta`, `eta`, `extra` -/

def elimStepW_constEq {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {E n G c kNum A B ls1 ls2 : Preterm}
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hc : LHasType cur c nameSortIdx)
    (hkN : LHasType cur kNum numSortIdx) (hB : LHasType cur B exprSortIdx)
    (hls1 : LHasType cur ls1 levelsSortIdx) (hls2 : LHasType cur ls2 levelsSortIdx)
    {A₀ : Preterm} (idxHas : Nat)
    (hHasData : ∃ hltHas : idxHas < hyps.length,
      InstReady ctx₀ A₀ ∧ LAlphaEq cur A₀ A ∧ hyps[idxHas]'hltHas = mkHas E c kNum A₀)
    (wS : CheckedW cur hyps (mkSameLevels n kNum ls1 ls2))
    (hie : InstExprW cur hyps ls1 [] A B) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkConst c ls1))
          (canonAt base [] (mkConst c ls2)) (canonAt base [] B))) :=
  have hrA₀ : InstReady ctx₀ A₀ := hHasData.choose_spec.1
  have hαA₀ : LAlphaEq cur A₀ A := hHasData.choose_spec.2.1
  have hgetHas : hyps[idxHas]? = some (mkHas E c kNum A₀) := by
    obtain ⟨hlt, _, _, hget⟩ := hHasData
    rw [List.getElem?_eq_getElem hlt, hget]
  let hie₀ := hie.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := [])
    (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαA₀
  have hrA₀' : InstReady cur A₀ := by rw [hcur]; exact hrA₀.weakenContext _
  let rI := hie₀.realize hwf hg hls1 hrA₀'
  let B' := rI.1
  have htB' : LHasType cur B' exprSortIdx := rI.2.1.down.1
  have hαB' : LAlphaEq cur B' B := rI.2.1.down.2.1
  Sigma.mk cur.length (⟨Nat.le_refl _⟩, fun base hbase =>
    let k1 := max (max wS.1 rI.2.2.1) (base - cur.length + binderDepthOf G)
    let pCE := ProofWitness.theoremApp constEqAxIdx
      [E, n, canonAt base [] G, c, kNum, A₀, B', ls1, ls2]
      [.hyp idxHas, wS.2.1, rI.2.2.2.1]
    have hCE : LChecks (extCtx cur k1) hyps pCE
        (mkEq E n (canonAt base [] G) (mkConst c ls1) (mkConst c ls2) B') :=
      check_constEq (hE.weakenContext _) (hn.weakenContext _)
        (canonAt_hasType_scope hwf hbase (by omega) hG)
        (hc.weakenContext _) (hkN.weakenContext _)
        (hrA₀'.hasType.weakenContext _) (htB'.weakenContext _)
        (hls1.weakenContext _) (hls2.weakenContext _)
        (.hyp hgetHas)
        (extCtx_lchecks_mono (by omega) wS.2.2.down)
        (extCtx_lchecks_mono (by omega) rI.2.2.2.2.down)
    eqAlignToCanonWitness hwf hg hbase hE hn
      (canonAt_hasType_scope hwf hbase (by omega) hG)
      (hasType_mkConst (hc.weakenContext _) (hls1.weakenContext _))
      (hasType_mkConst (hc.weakenContext _) (hls2.weakenContext _))
      (htB'.weakenContext _)
      (hasType_mkConst hc hls1) (hasType_mkConst hc hls2) hB
      (canonEq_refl _) (canonEq_refl _)
      (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) htB') hαB')
      pCE hCE)

/-- Opaque list maximum (prevents `omega` from splitting deeply nested `max` trees). -/
def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => max x (maxList xs)

theorem le_maxList {x : Nat} : ∀ {xs : List Nat}, x ∈ xs → x ≤ maxList xs
  | [], h => by cases h
  | y :: ys, h => by
      simp only [List.mem_cons] at h
      rcases h with rfl | h'
      · exact Nat.le_max_left _ _
      · exact le_trans (le_maxList h') (Nat.le_max_right _ _)

def elimStepW_appEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G f g a b A B R : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hf : LHasType cur f exprSortIdx)
    (hg' : LHasType cur g exprSortIdx) (ha : LHasType cur a exprSortIdx)
    (hb : LHasType cur b exprSortIdx) (hA : LHasType cur A exprSortIdx)
    (hB : LHasType cur B exprSortIdx) (hR : LHasType cur R exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hna : ¬ Preterm.Occurs x a)
    (hnb : ¬ Preterm.Occurs x b) (hnA : ¬ Preterm.Occurs x A)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (run1 : ∀ base ≥ M1, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] g) (canonAt base [] (mkPi (.var x) A B))))
    (run2 : ∀ base ≥ M2, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] b) (canonAt base [] A)))
    (hsr : SubstRel x a B R) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkApp f a))
          (canonAt base [] (mkApp g b)) (canonAt base [] R))) :=
  Sigma.mk (max M1 M2) (⟨by omega⟩, fun base hbase =>
    let w1 := run1 base (by omega)
    let w2 := run2 base (by omega)
    have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
    let dB := base + binderDepthOf a
    let bList := [w1.1, w2.1,
      base - cur.length + binderDepthOf G,
      base - cur.length + binderDepthOf f,
      base - cur.length + binderDepthOf g,
      base - cur.length + binderDepthOf a,
      base - cur.length + binderDepthOf b,
      base - cur.length + binderDepthOf A,
      base - cur.length + binderDepthOf (mkPi (.var x) A B),
      dB - cur.length + binderDepthOf B]
    let kPre := maxList bList
    have hk1 : w1.1 ≤ kPre := le_maxList (by simp [bList])
    have hk2 : w2.1 ≤ kPre := le_maxList (by simp [bList])
    have hkG : base + binderDepthOf G ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf G ≤ kPre := le_maxList (by simp [bList]); omega
    have hkf : base + binderDepthOf f ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf f ≤ kPre := le_maxList (by simp [bList]); omega
    have hkg : base + binderDepthOf g ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf g ≤ kPre := le_maxList (by simp [bList]); omega
    have hka : base + binderDepthOf a ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf a ≤ kPre := le_maxList (by simp [bList]); omega
    have hkb : base + binderDepthOf b ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf b ≤ kPre := le_maxList (by simp [bList]); omega
    have hkA : base + binderDepthOf A ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf A ≤ kPre := le_maxList (by simp [bList]); omega
    have hkPi : base + binderDepthOf (mkPi (.var x) A B) ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf (mkPi (.var x) A B) ≤ kPre := le_maxList (by simp [bList]); omega
    have hkB : dB + binderDepthOf B ≤ cur.length + kPre := by have : dB - cur.length + binderDepthOf B ≤ kPre := le_maxList (by simp [bList]); omega
    have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) hkG hG
    have hfc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkf hf
    have hgc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkg hg'
    have hac := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hka ha
    have hbc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb hb
    have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkA hA
    have hBc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB hB
    have hPic := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkPi (hasType_mkPi hx hA hB)
    have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hPiCanonEq : CanonEq (canonAt base [] (mkPi (.var x) A B)) (mkPi (.var x) (canonAt base [] A) (canonAt dB [] B)) :=
      canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) (hasType_mkPi hx hA hB).varsBelow) (hasType_mkPi hx hA hB))
        (canonEq_mkPi (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA))
          (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)))
    let wAl := eqAlignWitness (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
      (hE.weakenContext _) (hn.weakenContext _) hGc hfc hgc hPic
      hfc hgc (hasType_mkPi hxk hAc hBc) (canonEq_refl _) (canonEq_refl _) hPiCanonEq
      w1.2.1 (extCtx_lchecks_mono hk1 w1.2.2.down)
    let kMid := kPre + wAl.1
    have h1' : LChecks (extCtx cur kMid) hyps wAl.2.1
        (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] g)
          (mkPi (.var x) (canonAt base [] A) (canonAt dB [] B))) := by
      rw [← extCtx_add]; exact wAl.2.2.down
    have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hordB : CanonOrdered dB (canonAt dB [] B) :=
      canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
        (fun _ h => by simp at h) (varsBelow_mono (by omega) hB.varsBelow) hB
    have hvbaC : Preterm.VarsBelow dB (canonAt base [] a) :=
      canonAt_varsBelow (varsBelow_mono (by omega) ha.varsBelow) (fun _ h => by simp at h)
    have hnaC : ¬ Preterm.Occurs x (canonAt base [] a) := not_occurs_canonAt_nil (by omega) hna
    let rSub := synthSubstCanon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
      hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
      (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
    let R' := replaceVar x (canonAt base [] a) (canonAt dB [] B)
    have hR't : LHasType (extCtx cur kMid) R' exprSortIdx :=
      replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
    let pApp := ProofWitness.theoremApp appEqAxIdx
      [.var x, E, n, canonAt base [] G, canonAt base [] f, canonAt base [] g,
       canonAt base [] a, canonAt base [] b, canonAt base [] A, canonAt dB [] B, R']
      [wAl.2.1, w2.2.1, rSub.1]
    have hApp : LChecks (extCtx cur kMid) hyps pApp
        (mkEq E n (canonAt base [] G) (mkApp (canonAt base [] f) (canonAt base [] a))
          (mkApp (canonAt base [] g) (canonAt base [] b)) R') :=
      check_appEq (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
        (hE.weakenContext _) (hn.weakenContext _)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hgc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hbc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hR't
        (not_occurs_canonAt_nil (by omega) hnG) hnaC
        (not_occurs_canonAt_nil (by omega) hnb)
        (not_occurs_canonAt_nil (by omega) hnA)
        (not_occurs_replaceVar_self hnaC)
        h1' (extCtx_lchecks_mono (le_trans hk2 (Nat.le_add_right _ _)) w2.2.2.down) rSub.2.down
    have hR'eq : CanonEq R' R := hsr base dB (by omega)
      (varsBelow_mono (by omega) ha.varsBelow)
      (varsBelow_mono (by omega) hB.varsBelow)
      (varsBelow_mono (by omega) hR.varsBelow) (Nat.le_refl _)
    eqAlignToCanonWitness hwf hg (by omega) hE hn
      (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
      (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hfc) (extCtx_hasType_mono (Nat.le_add_right _ _) hac))
      (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hgc) (extCtx_hasType_mono (Nat.le_add_right _ _) hbc))
      hR't (hasType_mkApp hf ha) (hasType_mkApp hg' hb) hR
      (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) ha.varsBelow) ha))
      (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hg'.varsBelow) hg')
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
      hR'eq pApp hApp)

def elimStepW_lamEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A C b d B u : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hC : LHasType cur C exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hd' : LHasType cur d exprSortIdx) (hB : LHasType cur B exprSortIdx)
    (hu : LHasType cur u levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (run1 : ∀ base ≥ M1, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (canonAt base [] (mkUniv u))))
    (run2 : ∀ base ≥ M2, CheckedW cur hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] d) (canonAt base [] B))) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkLam (.var x) A b))
          (canonAt base [] (mkLam (.var x) C d)) (canonAt base [] (mkPi (.var x) A B)))) :=
  Sigma.mk (max M1 M2) (⟨by omega⟩, fun base hbase =>
    let w1 := run1 base (by omega)
    let w2 := run2 base (by omega)
    have hEqU : canonAt base [] (mkUniv u) = mkUniv u := by
      rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu]
    have h1u : LChecks (extCtx cur w1.1) hyps w1.2.1
        (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (mkUniv u)) :=
      lchecks_eq (by rw [hEqU]) w1.2.2.down
    have hEqP : canonAt base [] (mkPush G (.var x) A) = mkPush (canonAt base [] G) (.var x) (canonAt base [] A) := by
      rw [canonAt_mkPush, canonAt_var]; rfl
    have h2p : LChecks (extCtx cur w2.1) hyps w2.2.1
        (mkEq E n (mkPush (canonAt base [] G) (.var x) (canonAt base [] A))
          (canonAt base [] b) (canonAt base [] d) (canonAt base [] B)) :=
      lchecks_eq (by rw [hEqP]) w2.2.2.down
    have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
    let k := max (max w1.1 w2.1) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf C) (max (binderDepthOf b) (max (binderDepthOf d) (binderDepthOf B))))))
    have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hGc := canonAt_hasType_scope (d := base) (k := k) hwf (by omega) (by omega) hG
    have hAc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
    have hCc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hC
    have hbc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
    have hdc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hd'
    have hBc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB
    let pLam := ProofWitness.theoremApp lamEqAxIdx
      [.var x, E, n, canonAt base [] G, canonAt base [] A, canonAt base [] C,
       canonAt base [] b, canonAt base [] d, canonAt base [] B, u]
      [w1.2.1, w2.2.1]
    have hLam : LChecks (extCtx cur k) hyps pLam
        (mkEq E n (canonAt base [] G)
          (mkLam (.var x) (canonAt base [] A) (canonAt base [] b))
          (mkLam (.var x) (canonAt base [] C) (canonAt base [] d))
          (mkPi (.var x) (canonAt base [] A) (canonAt base [] B))) :=
      check_lamEq (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
        (hE.weakenContext _) (hn.weakenContext _) hGc hAc hCc hbc hdc hBc (hu.weakenContext _)
        (not_occurs_canonAt_nil (by omega) hnG)
        (not_occurs_canonAt_nil (by omega) hnA)
        (not_occurs_canonAt_nil (by omega) hnC)
        (extCtx_lchecks_mono (by omega) h1u) (extCtx_lchecks_mono (by omega) h2p)
    eqAlignToCanonWitness hwf hg (by omega) hE hn hGc
      (hasType_mkLam hxk hAc hbc) (hasType_mkLam hxk hCc hdc) (hasType_mkPi hxk hAc hBc)
      (hasType_mkLam hx hA hb) (hasType_mkLam hx hC hd') (hasType_mkPi hx hA hB)
      (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
      (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hC.varsBelow) hC)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hd'.varsBelow) hd'))
      (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
      pLam hLam)

def elimStepW_piEq {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A C b d u v : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hC : LHasType cur C exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hd' : LHasType cur d exprSortIdx) (hu : LHasType cur u levelSortIdx)
    (hv : LHasType cur v levelSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hnC : ¬ Preterm.Occurs x C)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (run1 : ∀ base ≥ M1, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (canonAt base [] (mkUniv u))))
    (run2 : ∀ base ≥ M2, CheckedW cur hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] d) (canonAt base [] (mkUniv v)))) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkPi (.var x) A b))
          (canonAt base [] (mkPi (.var x) C d)) (canonAt base [] (mkUniv (mkImax u v))))) :=
  have himax : LHasType cur (mkImax u v) levelSortIdx :=
    hasType_applyArgs_of_fits (rfl : leanAlphaTheory.termSignature imaxTermIdx = some ⟨[.regular levelSortIdx ∅, .regular levelSortIdx ∅], levelSortIdx, ∅⟩)
      (.cons (.regular hu) (.cons (.regular hv) .nil))
  Sigma.mk (max M1 M2) (⟨by omega⟩, fun base hbase =>
    let w1 := run1 base (by omega)
    let w2 := run2 base (by omega)
    have hEqU : canonAt base [] (mkUniv u) = mkUniv u := by
      rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu]
    have h1u : LChecks (extCtx cur w1.1) hyps w1.2.1
        (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] C) (mkUniv u)) :=
      lchecks_eq (by rw [hEqU]) w1.2.2.down
    have hEqP : canonAt base [] (mkPush G (.var x) A) = mkPush (canonAt base [] G) (.var x) (canonAt base [] A) := by
      rw [canonAt_mkPush, canonAt_var]; rfl
    have hEqV : canonAt base [] (mkUniv v) = mkUniv v := by
      rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hv]
    have h2v : LChecks (extCtx cur w2.1) hyps w2.2.1
        (mkEq E n (mkPush (canonAt base [] G) (.var x) (canonAt base [] A))
          (canonAt base [] b) (canonAt base [] d) (mkUniv v)) :=
      lchecks_eq (by rw [hEqP, hEqV]) w2.2.2.down
    have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
    let k := max (max w1.1 w2.1) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf C) (max (binderDepthOf b) (binderDepthOf d)))))
    have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hGc := canonAt_hasType_scope (d := base) (k := k) hwf (by omega) (by omega) hG
    have hAc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
    have hCc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hC
    have hbc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
    have hdc := canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hd'
    let pPi := ProofWitness.theoremApp piEqAxIdx
      [.var x, E, n, canonAt base [] G, canonAt base [] A, canonAt base [] C,
       canonAt base [] b, canonAt base [] d, u, v]
      [w1.2.1, w2.2.1]
    have hPi : LChecks (extCtx cur k) hyps pPi
        (mkEq E n (canonAt base [] G)
          (mkPi (.var x) (canonAt base [] A) (canonAt base [] b))
          (mkPi (.var x) (canonAt base [] C) (canonAt base [] d))
          (mkUniv (mkImax u v))) :=
      check_piEq (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
        (hE.weakenContext _) (hn.weakenContext _) hGc hAc hCc hbc hdc
        (hu.weakenContext _) (hv.weakenContext _)
        (not_occurs_canonAt_nil (by omega) hnG)
        (not_occurs_canonAt_nil (by omega) hnA)
        (not_occurs_canonAt_nil (by omega) hnC)
        (extCtx_lchecks_mono (by omega) h1u) (extCtx_lchecks_mono (by omega) h2v)
    eqAlignToCanonWitness hwf hg (by omega) hE hn hGc
      (hasType_mkPi hxk hAc hbc) (hasType_mkPi hxk hCc hdc) (hasType_mkUniv (himax.weakenContext _))
      (hasType_mkPi hx hA hb) (hasType_mkPi hx hC hd') (hasType_mkUniv himax)
      (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
      (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hC.varsBelow) hC)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hd'.varsBelow) hd'))
      (canonEq_refl _) pPi hPi)

def elimStepW_beta {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A a b B r T : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (ha : LHasType cur a exprSortIdx) (hb : LHasType cur b exprSortIdx)
    (hB : LHasType cur B exprSortIdx) (hr : LHasType cur r exprSortIdx)
    (hT : LHasType cur T exprSortIdx)
    (hnG : ¬ Preterm.Occurs x G) (hnA : ¬ Preterm.Occurs x A) (hna : ¬ Preterm.Occurs x a)
    {M1 M2 : Nat} (hM1 : cur.length ≤ M1) (hM2 : cur.length ≤ M2)
    (run1 : ∀ base ≥ M1, CheckedW cur hyps
      (mkEq E n (canonAt base [] (mkPush G (.var x) A)) (canonAt base [] b) (canonAt base [] b) (canonAt base [] B)))
    (run2 : ∀ base ≥ M2, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] a) (canonAt base [] a) (canonAt base [] A)))
    (hsr1 : SubstRel x a b r) (hsr2 : SubstRel x a B T) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkApp (mkLam (.var x) A b) a))
          (canonAt base [] r) (canonAt base [] T))) :=
  Sigma.mk (max M1 M2) (⟨by omega⟩, fun base hbase =>
    let w1 := run1 base (by omega)
    let w2 := run2 base (by omega)
    have hEqP : canonAt base [] (mkPush G (.var x) A) = mkPush (canonAt base [] G) (.var x) (canonAt base [] A) := by
      rw [canonAt_mkPush, canonAt_var]; rfl
    have h1p : LChecks (extCtx cur w1.1) hyps w1.2.1
        (mkEq E n (mkPush (canonAt base [] G) (.var x) (canonAt base [] A))
          (canonAt base [] b) (canonAt base [] b) (canonAt base [] B)) :=
      hEqP ▸ w1.2.2.down
    have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
    let dB := base + binderDepthOf a
    let bList := [w1.1, w2.1,
      base - cur.length + binderDepthOf G,
      base - cur.length + binderDepthOf A,
      base - cur.length + binderDepthOf a,
      base - cur.length + binderDepthOf b,
      base - cur.length + binderDepthOf B,
      dB - cur.length + binderDepthOf b,
      dB - cur.length + binderDepthOf B]
    let kPre := maxList bList
    have hk1 : w1.1 ≤ kPre := le_maxList (by simp [bList])
    have hk2 : w2.1 ≤ kPre := le_maxList (by simp [bList])
    have hkG : base + binderDepthOf G ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf G ≤ kPre := le_maxList (by simp [bList]); omega
    have hkA : base + binderDepthOf A ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf A ≤ kPre := le_maxList (by simp [bList]); omega
    have hka : base + binderDepthOf a ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf a ≤ kPre := le_maxList (by simp [bList]); omega
    have hkb0 : base + binderDepthOf b ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf b ≤ kPre := le_maxList (by simp [bList]); omega
    have hkB0 : base + binderDepthOf B ≤ cur.length + kPre := by have : base - cur.length + binderDepthOf B ≤ kPre := le_maxList (by simp [bList]); omega
    have hkb : dB + binderDepthOf b ≤ cur.length + kPre := by have : dB - cur.length + binderDepthOf b ≤ kPre := le_maxList (by simp [bList]); omega
    have hkB : dB + binderDepthOf B ≤ cur.length + kPre := by have : dB - cur.length + binderDepthOf B ≤ kPre := le_maxList (by simp [bList]); omega
    have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) hkG hG
    have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkA hA
    have hac := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hka ha
    have hbc0 := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb0 hb
    have hBc0 := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB0 hB
    have hbc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkb hb
    have hBc := canonAt_hasType_expr (d := dB) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) hkB hB
    have hcbEq : CanonEq (canonAt base [] b) (canonAt dB [] b) :=
      canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb)
        (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
    have hcBEq : CanonEq (canonAt base [] B) (canonAt dB [] B) :=
      canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)
        (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
    let wAl := eqAlignWitness (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
      (hE.weakenContext _) (hn.weakenContext _) (hasType_mkPush hGc (.var hxk) hAc)
      hbc0 hbc0 hBc0 hbc hbc hBc hcbEq hcbEq hcBEq
      w1.2.1 (extCtx_lchecks_mono hk1 h1p)
    let kMid := kPre + wAl.1
    have h1' : LChecks (extCtx cur kMid) hyps wAl.2.1
        (mkEq E n (mkPush (canonAt base [] G) (.var x) (canonAt base [] A))
          (canonAt dB [] b) (canonAt dB [] b) (canonAt dB [] B)) := by
      rw [← extCtx_add]; exact wAl.2.2.down
    have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hordb : CanonOrdered dB (canonAt dB [] b) :=
      canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
        (fun _ h => by simp at h) (varsBelow_mono (by omega) hb.varsBelow) hb
    have hordB : CanonOrdered dB (canonAt dB [] B) :=
      canonAt_canonOrdered_expr (d := dB) (env := []) hwf (fun _ h => by simp at h)
        (fun _ h => by simp at h) (varsBelow_mono (by omega) hB.varsBelow) hB
    have hvbaC : Preterm.VarsBelow dB (canonAt base [] a) :=
      canonAt_varsBelow (varsBelow_mono (by omega) ha.varsBelow) (fun _ h => by simp at h)
    have hnaC : ¬ Preterm.Occurs x (canonAt base [] a) := not_occurs_canonAt_nil (by omega) hna
    let rSub1 := synthSubstCanon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
      hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
      (extCtx_hasType_mono (Nat.le_add_right _ _) hbc) hordb
    let rSub2 := synthSubstCanon (hyps := hyps) (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid)
      hxkM (by omega) (extCtx_hasType_mono (Nat.le_add_right _ _) hac) hvbaC hnaC
      (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
    let r' := replaceVar x (canonAt base [] a) (canonAt dB [] b)
    let T' := replaceVar x (canonAt base [] a) (canonAt dB [] B)
    have hr't : LHasType (extCtx cur kMid) r' exprSortIdx :=
      replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hbc) hordb
    have hT't : LHasType (extCtx cur kMid) T' exprSortIdx :=
      replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf kMid) hxkM (by omega)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hordB
    let pBeta := ProofWitness.theoremApp betaAxIdx
      [.var x, E, n, canonAt base [] G, canonAt base [] A, canonAt base [] a,
       canonAt dB [] b, canonAt dB [] B, r', T']
      [wAl.2.1, w2.2.1, rSub1.1, rSub2.1]
    have hBeta : LChecks (extCtx cur kMid) hyps pBeta
        (mkEq E n (canonAt base [] G)
          (mkApp (mkLam (.var x) (canonAt base [] A) (canonAt dB [] b)) (canonAt base [] a)) r' T') :=
      check_beta (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
        (hE.weakenContext _) (hn.weakenContext _)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hbc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hBc) hr't hT't
        (not_occurs_canonAt_nil (by omega) hnG)
        (not_occurs_canonAt_nil (by omega) hnA) hnaC
        (not_occurs_replaceVar_self hnaC) (not_occurs_replaceVar_self hnaC)
        h1' (extCtx_lchecks_mono (le_trans hk2 (Nat.le_add_right _ _)) w2.2.2.down) rSub1.2.down rSub2.2.down
    have hr'eq : CanonEq r' r := hsr1 base dB (by omega)
      (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) hb.varsBelow)
      (varsBelow_mono (by omega) hr.varsBelow) (Nat.le_refl _)
    have hT'eq : CanonEq T' T := hsr2 base dB (by omega)
      (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) hB.varsBelow)
      (varsBelow_mono (by omega) hT.varsBelow) (Nat.le_refl _)
    eqAlignToCanonWitness hwf hg (by omega) hE hn
      (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
      (hasType_mkApp (hasType_mkLam hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hbc))
        (extCtx_hasType_mono (Nat.le_add_right _ _) hac))
      hr't hT't (hasType_mkApp (hasType_mkLam hx hA hb) ha) hr hT
      (canonEq_mkApp (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hb.varsBelow) hb))
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) ha.varsBelow) ha))
      hr'eq hT'eq pBeta hBeta)

def elimStepW_eta {cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {x : Nat} {E n G A f B : Preterm}
    (hx : cur[x]? = some (.bound exprSortIdx))
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hA : LHasType cur A exprSortIdx)
    (hf : LHasType cur f exprSortIdx) (hB : LHasType cur B exprSortIdx)
    (hnA : ¬ Preterm.Occurs x A) (hnf : ¬ Preterm.Occurs x f)
    {M : Nat} (hM : cur.length ≤ M)
    (run : ∀ base ≥ M, CheckedW cur hyps
      (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] f) (canonAt base [] (mkPi (.var x) A B)))) :
    Σ M' : Nat, PLift (cur.length ≤ M') ×
      (∀ base ≥ M', CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] (mkLam (.var x) A (mkApp f (.var x))))
          (canonAt base [] f) (canonAt base [] (mkPi (.var x) A B)))) :=
  Sigma.mk M (⟨hM⟩, fun base hbase =>
    let w0 := run base hbase
    have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
    let kPre := max w0.1 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf f) (max (binderDepthOf B) (binderDepthOf (mkPi (.var x) A B))))))
    have hxk : (extCtx cur kPre)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    have hGc := canonAt_hasType_scope (d := base) (k := kPre) hwf (by omega) (by omega) hG
    have hAc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
    have hfc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hf
    have hBc := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB
    have hPic := canonAt_hasType_expr (d := base) (k := kPre) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) (hasType_mkPi hx hA hB)
    have hPiEq : CanonEq (canonAt base [] (mkPi (.var x) A B)) (mkPi (.var x) (canonAt base [] A) (canonAt base [] B)) :=
      canonEq_trans (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) (hasType_mkPi hx hA hB).varsBelow) (hasType_mkPi hx hA hB))
        (canonEq_mkPi (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA))
          (canonEq_symm (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB)))
    let wAl := eqAlignWitness (extCtx_wellFormed hwf kPre) (extCtx_groundRegular hg kPre)
      (hE.weakenContext _) (hn.weakenContext _) hGc hfc hfc hPic
      hfc hfc (hasType_mkPi hxk hAc hBc) (canonEq_refl _) (canonEq_refl _) hPiEq
      w0.2.1 (extCtx_lchecks_mono (by omega) w0.2.2.down)
    let kMid := kPre + wAl.1
    have h0' : LChecks (extCtx cur kMid) hyps wAl.2.1
        (mkEq E n (canonAt base [] G) (canonAt base [] f) (canonAt base [] f)
          (mkPi (.var x) (canonAt base [] A) (canonAt base [] B))) := by
      rw [← extCtx_add]; exact wAl.2.2.down
    have hxkM : (extCtx cur kMid)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
    let pEta := ProofWitness.theoremApp etaAxIdx
      [.var x, E, n, canonAt base [] G, canonAt base [] A, canonAt base [] f, canonAt base [] B]
      [wAl.2.1]
    have hEta : LChecks (extCtx cur kMid) hyps pEta
        (mkEq E n (canonAt base [] G)
          (mkLam (.var x) (canonAt base [] A) (mkApp (canonAt base [] f) (.var x)))
          (canonAt base [] f) (mkPi (.var x) (canonAt base [] A) (canonAt base [] B))) :=
      check_eta (extCtx_wellFormed hwf kMid) (extCtx_groundRegular hg kMid) hxkM
        (hE.weakenContext _) (hn.weakenContext _)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
        (extCtx_hasType_mono (Nat.le_add_right _ _) hBc)
        (not_occurs_canonAt_nil (by omega) hnA) (not_occurs_canonAt_nil (by omega) hnf) h0'
    eqAlignToCanonWitness hwf hg (by omega) hE hn
      (extCtx_hasType_mono (Nat.le_add_right _ _) hGc)
      (hasType_mkLam hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc)
        (hasType_mkApp (extCtx_hasType_mono (Nat.le_add_right _ _) hfc) (.var hxkM)))
      (extCtx_hasType_mono (Nat.le_add_right _ _) hfc)
      (hasType_mkPi hxkM (extCtx_hasType_mono (Nat.le_add_right _ _) hAc) (extCtx_hasType_mono (Nat.le_add_right _ _) hBc))
      (hasType_mkLam hx hA (hasType_mkApp hf (.var hx))) hf (hasType_mkPi hx hA hB)
      (canonEq_mkLam (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_mkApp (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf) (canonEq_refl _)))
      (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hf.varsBelow) hf)
      (canonEq_mkPi (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hA.varsBelow) hA)
        (canonEq_canonAt_self_expr hwf (varsBelow_mono (by omega) hB.varsBelow) hB))
      pEta hEta)

def elimStepW_extra {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {E n G kNum a b T l r A ls : Preterm}
    (hE : LHasType cur E worldSortIdx) (hn : LHasType cur n numSortIdx)
    (hG : LHasType cur G scopeSortIdx) (hkN : LHasType cur kNum numSortIdx)
    (hl : LHasType cur l exprSortIdx) (hr : LHasType cur r exprSortIdx)
    (hA : LHasType cur A exprSortIdx) (hls : LHasType cur ls levelsSortIdx)
    {a₀ b₀ T₀ : Preterm} (idxEq : Nat)
    (hEqData : ∃ hltEq : idxEq < hyps.length,
      InstReady ctx₀ a₀ ∧ InstReady ctx₀ b₀ ∧ InstReady ctx₀ T₀ ∧
      LAlphaEq cur a₀ a ∧ LAlphaEq cur b₀ b ∧ LAlphaEq cur T₀ T ∧
      hyps[idxEq]'hltEq = mkEquation E kNum a₀ b₀ T₀)
    (wS : CheckedW cur hyps (mkSameLevels n kNum ls ls))
    (hieL : InstExprW cur hyps ls [] a l)
    (hieR : InstExprW cur hyps ls [] b r)
    (hieT : InstExprW cur hyps ls [] T A) :
    Σ M : Nat, PLift (cur.length ≤ M) ×
      (∀ base ≥ M, CheckedW cur hyps
        (mkEq E n (canonAt base [] G) (canonAt base [] l) (canonAt base [] r) (canonAt base [] A))) :=
  have hra₀ : InstReady ctx₀ a₀ := hEqData.choose_spec.1
  have hrb₀ : InstReady ctx₀ b₀ := hEqData.choose_spec.2.1
  have hrT₀ : InstReady ctx₀ T₀ := hEqData.choose_spec.2.2.1
  have hαa : LAlphaEq cur a₀ a := hEqData.choose_spec.2.2.2.1
  have hαb : LAlphaEq cur b₀ b := hEqData.choose_spec.2.2.2.2.1
  have hαT : LAlphaEq cur T₀ T := hEqData.choose_spec.2.2.2.2.2.1
  have hgetEq : hyps[idxEq]? = some (mkEquation E kNum a₀ b₀ T₀) := by
    obtain ⟨hlt, _, _, _, _, _, _, hget⟩ := hEqData
    rw [List.getElem?_eq_getElem hlt, hget]
  have hra₀' : InstReady cur a₀ := by rw [hcur]; exact hra₀.weakenContext _
  have hrb₀' : InstReady cur b₀ := by rw [hcur]; exact hrb₀.weakenContext _
  have hrT₀' : InstReady cur T₀ := by rw [hcur]; exact hrT₀.weakenContext _
  let hieL₀ := hieL.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := []) (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαa
  let hieR₀ := hieR.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := []) (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαb
  let hieT₀ := hieT.alpha_left hwf (ρ₁ := []) (ρ₂ := []) (ρ := []) (fun _ _ _ h1 h2 => Eq.trans h1 h2) hαT
  let rL := hieL₀.realize hwf hg hls hra₀'
  let rR := hieR₀.realize hwf hg hls hrb₀'
  let rT := hieT₀.realize hwf hg hls hrT₀'
  Sigma.mk cur.length (⟨Nat.le_refl _⟩, fun base hbase =>
    let k1 := max (max wS.1 (max rL.2.2.1 (max rR.2.2.1 rT.2.2.1))) (base - cur.length + binderDepthOf G)
    let pEx := ProofWitness.theoremApp extraAxIdx
      [E, n, canonAt base [] G, kNum, a₀, b₀, T₀, rL.1, rR.1, rT.1, ls]
      [.hyp idxEq, wS.2.1, rL.2.2.2.1, rR.2.2.2.1, rT.2.2.2.1]
    have hEx : LChecks (extCtx cur k1) hyps pEx (mkEq E n (canonAt base [] G) rL.1 rR.1 rT.1) :=
      check_extra (hE.weakenContext _) (hn.weakenContext _)
        (canonAt_hasType_scope hwf hbase (by omega) hG) (hkN.weakenContext _)
        (hra₀'.hasType.weakenContext _) (hrb₀'.hasType.weakenContext _) (hrT₀'.hasType.weakenContext _)
        (rL.2.1.down.1.weakenContext _) (rR.2.1.down.1.weakenContext _) (rT.2.1.down.1.weakenContext _)
        (hls.weakenContext _)
        (.hyp hgetEq)
        (extCtx_lchecks_mono (by omega) wS.2.2.down)
        (extCtx_lchecks_mono (by omega) rL.2.2.2.2.down)
        (extCtx_lchecks_mono (by omega) rR.2.2.2.2.down)
        (extCtx_lchecks_mono (by omega) rT.2.2.2.2.down)
    eqAlignToCanonWitness hwf hg hbase hE hn
      (canonAt_hasType_scope hwf hbase (by omega) hG)
      (rL.2.1.down.1.weakenContext _) (rR.2.1.down.1.weakenContext _) (rT.2.1.down.1.weakenContext _)
      hl hr hA
      (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) rL.2.1.down.1) rL.2.1.down.2.1)
      (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) rR.2.1.down.1) rR.2.1.down.2.1)
      (canonEq_of_alphaEq (noSubst_of_hasType_expr_or_scope (by decide) rT.2.1.down.1) rT.2.1.down.2.1)
      pEx hEx)

/-! ### Constructive axiom-group eliminators (`48..53`, `54..58`, `59..73`, `74..81`),
all driven live from `SpecTables.leanAlphaTheory` via `eq_axDecl` (zero restated `TheoremDecl`s) -/

theorem absurd_bound_nonvar {ctx binders : Context} {args : List Preterm} {p s : Nat} {a : Preterm}
    (hadm : Substitution.Admissible leanAlphaTheory.termSignature binders ctx args)
    (hb : binders[p]? = some (.bound s)) (ha : args[p]? = some a) (h : ∀ x, a ≠ .var x) : False := by
  cases admissible_fits_at hadm hb ha with
  | bound => exact h _ rfl

theorem inst_args_len {cur : Context} {idx n : Nat} {args : List Preterm} {inst : TheoremInstance}
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl idx) args inst)
    (hlen : (axDecl idx).arguments.length = n := by decide) :
    args.length = n :=
  (List.Forall₂.length_eq hinst.admissible.1).trans hlen

def elimW_instAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 48 ≤ index) (hhi : index < 54)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (premsW : ElimList ctx₀ cur hyps inst.hypotheses) :
    ElimWitness ctx₀ cur hyps inst.conclusion :=
  if h : index = 48 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 48) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 2), hinst0 with
    | [a0, ls], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with
              | bound hb => exact hb
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (.var x) (.var x)) rfl
            ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.var hx hx rfl))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 49 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 49) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 3), hinst0 with
    | [ls, l1, l2], _, hinst0 =>
        have hl1 := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular levelSortIdx ∅) rfl rfl)
        have hl2 := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular levelSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (mkUniv l1) (mkUniv l2)) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkInst ls l1 l2]) rfl
        let w0 := match hhypsEq ▸ premsW with | .cons w _ => w
        let cw := w0.asAtomic (by rw [mkInst, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.univ hl1 hl2 cw))
  else if h : index = 50 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 50) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 4), hinst0 with
    | [ls, c, xs, ys], _, hinst0 =>
        have hc := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular nameSortIdx ∅) rfl rfl)
        have hxs := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular levelsSortIdx ∅) rfl rfl)
        have hys := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular levelsSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (mkConst c xs) (mkConst c ys)) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkInstList ls xs ys]) rfl
        let w0 := match hhypsEq ▸ premsW with | .cons w _ => w
        let cw := w0.asAtomic (by rw [mkInstList, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.const hc hxs hys cw))
  else if h : index = 51 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 51) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [ls, f1, f2, a1, a2], _, hinst0 =>
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (mkApp f1 a1) (mkApp f2 a2)) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkInstExpr ls f1 f2, mkInstExpr ls a1 a2]) rfl
        let ⟨wf, wa⟩ : ElimWitness ctx₀ cur hyps (mkInstExpr ls f1 f2) ×
            ElimWitness ctx₀ cur hyps (mkInstExpr ls a1 a2) :=
          match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.app wf.asInstExpr wa.asInstExpr))
  else if h : index = 52 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 52) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 6), hinst0 with
    | [a0, ls, A1, A2, b1, b2], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (mkLam (.var x) A1 b1) (mkLam (.var x) A2 b2)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkInstExpr ls A1 A2, mkInstExpr ls b1 b2]) rfl
            let ⟨wA, wb⟩ : ElimWitness ctx₀ cur hyps (mkInstExpr ls A1 A2) ×
                ElimWitness ctx₀ cur hyps (mkInstExpr ls b1 b2) :=
              match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
            let hb' := wb.asInstExpr.mono_rho (ρ₂ := [(x, x)]) (fun i j hij => by
              cases hij; by_cases hix : i = x
              · exact Or.inl ⟨hix, hix⟩
              · exact Or.inr ⟨hix, hix, rfl⟩)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.lam hx hx wA.asInstExpr hb'))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 53 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 53) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 6), hinst0 with
    | [a0, ls, A1, A2, b1, b2], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkInstExpr ls (mkPi (.var x) A1 b1) (mkPi (.var x) A2 b2)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkInstExpr ls A1 A2, mkInstExpr ls b1 b2]) rfl
            let ⟨wA, wb⟩ : ElimWitness ctx₀ cur hyps (mkInstExpr ls A1 A2) ×
                ElimWitness ctx₀ cur hyps (mkInstExpr ls b1 b2) :=
              match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
            let hb' := wb.asInstExpr.mono_rho (ρ₂ := [(x, x)]) (fun i j hij => by
              cases hij; by_cases hix : i = x
              · exact Or.inl ⟨hix, hix⟩
              · exact Or.inr ⟨hix, hix, rfl⟩)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .instExpr (.pi hx hx wA.asInstExpr hb'))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else False.elim (by omega)

def elimW_substAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 54 ≤ index) (hhi : index < 59)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (premsW : ElimList ctx₀ cur hyps inst.hypotheses) :
    ElimWitness ctx₀ cur hyps inst.conclusion :=
  if h : index = 54 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 54) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 2), hinst0 with
    | [a0, a], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular exprSortIdx ∅) rfl rfl)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkSubst (.var x) a (.var x) a) rfl
            ElimWitness.mk htyConcl (hconcl.symm ▸ .subst (substRel_var hwf ha))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 55 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 55) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 3), hinst0 with
    | [a0, a, b], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular exprSortIdx ∅) rfl rfl)
            have hnb := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 2)
              (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkSubst (.var x) a b b) rfl
            ElimWitness.mk htyConcl (hconcl.symm ▸ .subst (substRel_fresh hwf hb hnb))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 56 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 56) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 6), hinst0 with
    | [a0, a, f, u, f', u'], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkSubst (.var x) a (mkApp f u) (mkApp f' u')) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkSubst (.var x) a f f', mkSubst (.var x) a u u']) rfl
            let ⟨wf, wu⟩ : ElimWitness ctx₀ cur hyps (mkSubst (.var x) a f f') ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a u u') :=
              match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .subst (substRel_app wf.asSubst wu.asSubst))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 57 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 57) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 7), hinst0 with
    | [a0, a1, a, A, A', b, b'], _, hinst0 =>
        match a0, a1, hinst0 with
        | .var x, .var y, hinst0 =>
            have hne := admissible_dv_bound_bound hg hinst0.admissible (i := 0) (j := 1) (s₁ := exprSortIdx) (s₂ := exprSortIdx) (by decide) rfl rfl rfl rfl
            have hnya := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 2) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkSubst (.var x) a (mkLam (.var y) A b) (mkLam (.var y) A' b')) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkSubst (.var x) a A A', mkSubst (.var x) a b b']) rfl
            let ⟨wA, wb⟩ : ElimWitness ctx₀ cur hyps (mkSubst (.var x) a A A') ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a b b') :=
              match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .subst (substRel_lam hne hnya wA.asSubst wb.asSubst))
        | .term _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 58 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 58) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 7), hinst0 with
    | [a0, a1, a, A, A', b, b'], _, hinst0 =>
        match a0, a1, hinst0 with
        | .var x, .var y, hinst0 =>
            have hne := admissible_dv_bound_bound hg hinst0.admissible (i := 0) (j := 1) (s₁ := exprSortIdx) (s₂ := exprSortIdx) (by decide) rfl rfl rfl rfl
            have hnya := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 2) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkSubst (.var x) a (mkPi (.var y) A b) (mkPi (.var y) A' b')) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkSubst (.var x) a A A', mkSubst (.var x) a b b']) rfl
            let ⟨wA, wb⟩ : ElimWitness ctx₀ cur hyps (mkSubst (.var x) a A A') ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a b b') :=
              match hhypsEq ▸ premsW with | .cons w1 (.cons w2 .nil) => (w1, w2)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .subst (substRel_pi hne hnya wA.asSubst wb.asSubst))
        | .term _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else False.elim (by omega)

def elimW_eqAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {m : Nat} (hcur : cur = extCtx ctx₀ m)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 59 ≤ index) (hhi : index < 74)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (premsW : ElimList ctx₀ cur hyps inst.hypotheses) :
    ElimWitness ctx₀ cur hyps inst.conclusion :=
  if h : index = 59 then -- `here`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 59) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 3), hinst0 with
    | [a0, G, A], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular scopeSortIdx ∅) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular exprSortIdx ∅) rfl rfl)
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 1) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 2) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkLookup (mkPush G (.var x) A) (.var x) A) rfl
            ElimWitness.mk htyConcl (hconcl.symm ▸ .lookup cur.length (Nat.le_refl _) (fun base hbase =>
              have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
              let k := base - cur.length + max (binderDepthOf G) (binderDepthOf A)
              have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
              Sigma.mk k (Sigma.mk (.theoremApp hereAxIdx [.var x, canonAt base [] G, canonAt base [] A] [])
                ⟨by
                  rw [canonAt_mkPush, canonAt_var]; simp only [substEnv]
                  exact check_here (extCtx_groundRegular hg k) hxk
                    (canonAt_hasType_scope hwf hbase (by omega) hG)
                    (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf hbase
                      (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
                    (not_occurs_canonAt_nil (by omega) hnG)
                    (not_occurs_canonAt_nil (by omega) hnA)⟩)))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 60 then -- `there`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 60) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, a1, G, A, B], _, hinst0 =>
        match a0, a1, hinst0 with
        | .var x, .var y, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hy : cur[y]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 1) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx {0}) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx {0}) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx {0}) rfl rfl)
            have hne := admissible_dv_bound_bound hg hinst0.admissible (i := 0) (j := 1) (s₁ := exprSortIdx) (s₂ := exprSortIdx) (by decide) rfl rfl rfl rfl
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 2) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := {0}) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 3) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := {0}) rfl rfl rfl rfl (by simp)
            have hnB := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 4) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := {0}) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkLookup (mkPush G (.var y) B) (.var x) A) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkLookup G (.var x) A]) rfl
            let w0 : ElimWitness ctx₀ cur hyps (mkLookup G (.var x) A) := match hhypsEq ▸ premsW with | .cons w .nil => w
            let lk := w0.asLookup
            have hM : cur.length ≤ lk.1 := lk.2.1.down
            ElimWitness.mk htyConcl (hconcl.symm ▸ .lookup lk.1 hM (fun base hbase =>
              let r0 := lk.2.2 base hbase
              have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
              have hylt : y < cur.length := (List.getElem?_eq_some_iff.mp hy).1
              let k := max r0.1 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (binderDepthOf B)))
              have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
              have hyk : (extCtx cur k)[y]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hylt]; exact hy
              Sigma.mk k (Sigma.mk (.theoremApp thereAxIdx
                  [.var x, .var y, canonAt base [] G, canonAt base [] A, canonAt base [] B] [r0.2.1])
                ⟨lchecks_eq (e₁ := mkLookup (mkPush (canonAt base [] G) (.var y) (canonAt base [] B)) (.var x) (canonAt base [] A))
                  (by rw [canonAt_mkPush, canonAt_var, canonAt_var]; rfl) (by
                  have h0' : LChecks (extCtx cur r0.1) hyps r0.2.1
                      (mkLookup (canonAt base [] G) (.var x) (canonAt base [] A)) :=
                    lchecks_eq (by rw [canonAt_var]; rfl) r0.2.2.down
                  exact check_there (extCtx_groundRegular hg k) hxk hyk hne
                    (canonAt_hasType_scope hwf (by omega) (by omega) hG)
                    (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
                    (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB)
                    (not_occurs_canonAt_nil (by omega) hnG)
                    (not_occurs_canonAt_nil (by omega) hnA)
                    (not_occurs_canonAt_nil (by omega) hnB)
                    (extCtx_lchecks_mono (Nat.le_max_left _ _) h0'))⟩)))
        | .term _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 61 then -- `var`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 61) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, E, n, G, A], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx {0}) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx {0}) rfl rfl)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (.var x) (.var x) A) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkLookup G (.var x) A]) rfl
            let w0 : ElimWitness ctx₀ cur hyps (mkLookup G (.var x) A) := match hhypsEq ▸ premsW with | .cons w .nil => w
            let lk := w0.asLookup
            have hM : cur.length ≤ lk.1 := lk.2.1.down
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq lk.1 hM (fun base hbase =>
              let r0 := lk.2.2 base hbase
              have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
              let k := max r0.1 (base - cur.length + max (binderDepthOf G) (binderDepthOf A))
              have hxk : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
              Sigma.mk k (Sigma.mk (.theoremApp varAxIdx
                  [.var x, E, n, canonAt base [] G, canonAt base [] A] [r0.2.1])
                ⟨lchecks_eq (e₁ := mkEq E n (canonAt base [] G) (.var x) (.var x) (canonAt base [] A))
                  (by rw [canonAt_var]; rfl) (by
                  have h0' : LChecks (extCtx cur r0.1) hyps r0.2.1
                      (mkLookup (canonAt base [] G) (.var x) (canonAt base [] A)) :=
                    lchecks_eq (by rw [canonAt_var]; rfl) r0.2.2.down
                  exact check_var (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k) hxk
                    (hE.weakenContext _) (hn.weakenContext _)
                    (canonAt_hasType_scope hwf (by omega) (by omega) hG)
                    (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
                    (extCtx_lchecks_mono (Nat.le_max_left _ _) h0'))⟩)))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 62 then -- `symm`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 62) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 6), hinst0 with
    | [E, n, G, a, b, A], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx ∅) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G b a A) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G a b A]) rfl
        let w0 : ElimWitness ctx₀ cur hyps (mkEq E n G a b A) := match hhypsEq ▸ premsW with | .cons w .nil => w
        let eq0 := w0.asEq
        have hM : cur.length ≤ eq0.1 := eq0.2.1.down
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq eq0.1 hM (fun base hbase =>
          let r0 := eq0.2.2 base hbase
          let k := max r0.1 (base - cur.length + max (binderDepthOf G) (max (binderDepthOf a) (max (binderDepthOf b) (binderDepthOf A))))
          Sigma.mk k (Sigma.mk (.theoremApp symmAxIdx
              [E, n, canonAt base [] G, canonAt base [] a, canonAt base [] b, canonAt base [] A] [r0.2.1])
            ⟨check_symm (hE.weakenContext _) (hn.weakenContext _)
              (canonAt_hasType_scope hwf (by omega) (by omega) hG)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
              (extCtx_lchecks_mono (Nat.le_max_left _ _) r0.2.2.down)⟩)))
  else if h : index = 63 then -- `trans`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 63) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 7), hinst0 with
    | [E, n, G, a, b, c, A], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx ∅) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
        have hc := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G a c A) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G a b A, mkEq E n G b c A]) rfl
        let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G a b A) ×
            ElimWitness ctx₀ cur hyps (mkEq E n G b c A) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
        let eq1 := w1.asEq
        let eq2 := w2.asEq
        have hM1 : cur.length ≤ eq1.1 := eq1.2.1.down
        have hM2 : cur.length ≤ eq2.1 := eq2.2.1.down
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq (max eq1.1 eq2.1) (by omega) (fun base hbase =>
          let r1 := eq1.2.2 base (by omega)
          let r2 := eq2.2.2 base (by omega)
          let k := max (max r1.1 r2.1) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf a) (max (binderDepthOf b) (max (binderDepthOf c) (binderDepthOf A)))))
          Sigma.mk k (Sigma.mk (.theoremApp transAxIdx
              [E, n, canonAt base [] G, canonAt base [] a, canonAt base [] b, canonAt base [] c, canonAt base [] A]
              [r1.2.1, r2.2.1])
            ⟨check_trans (hE.weakenContext _) (hn.weakenContext _)
              (canonAt_hasType_scope hwf (by omega) (by omega) hG)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hc)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
              (extCtx_lchecks_mono (by omega) r1.2.2.down) (extCtx_lchecks_mono (by omega) r2.2.2.down)⟩)))
  else if h : index = 64 then -- `sortEq`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 64) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [E, n, G, u, v], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have hu := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular levelSortIdx ∅) rfl rfl)
        have hv := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular levelSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkUniv u) (mkUniv v) (mkUniv (mkSucc u))) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEquiv n u v]) rfl
        let w0 := match hhypsEq ▸ premsW with | .cons w .nil => w
        let r0 := w0.asAtomic (by rw [mkEquiv, isAtomicClaimHead, headTermIdx_applyArgs]; decide)
        have hsu : LHasType cur (mkSucc u) levelSortIdx :=
          hasType_applyArgs_of_fits (rfl : leanAlphaTheory.termSignature succTermIdx = some ⟨[.regular levelSortIdx ∅], levelSortIdx, ∅⟩)
            (.cons (.regular hu) .nil)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq cur.length (Nat.le_refl _) (fun base hbase =>
          let k := max r0.1 (base - cur.length + binderDepthOf G)
          Sigma.mk k (Sigma.mk (.theoremApp sortEqAxIdx [E, n, canonAt base [] G, u, v] [r0.2.1])
            ⟨by
              rw [canonAt_mkUniv, canonAt_mkUniv, canonAt_mkUniv,
                canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu,
                canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hv,
                canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hsu]
              exact check_sortEq (hE.weakenContext _) (hn.weakenContext _)
                (canonAt_hasType_scope hwf hbase (by omega) hG)
                (hu.weakenContext _) (hv.weakenContext _)
                (extCtx_lchecks_mono (Nat.le_max_left _ _) r0.2.2.down)⟩)))
  else if h : index = 65 then -- `constEq`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 65) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 9), hinst0 with
    | [E, n, G, c, kNum, A, B, ls1, ls2], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have hc := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular nameSortIdx ∅) rfl rfl)
        have hkN := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular numSortIdx ∅) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx ∅) rfl rfl)
        have hls1 := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular levelsSortIdx ∅) rfl rfl)
        have hls2 := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular levelsSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkConst c ls1) (mkConst c ls2) B) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkHas E c kNum A, mkSameLevels n kNum ls1 ls2, mkInstExpr ls1 A B]) rfl
        let ⟨wH, wS, wI⟩ : ElimWitness ctx₀ cur hyps (mkHas E c kNum A) ×
            ElimWitness ctx₀ cur hyps (mkSameLevels n kNum ls1 ls2) ×
            ElimWitness ctx₀ cur hyps (mkInstExpr ls1 A B) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 .nil)) => (x1, x2, x3)
        let hasData := wH.asHas
        let rStep := elimStepW_constEq hwf hg hcur hE hn hG hc hkN hB hls1 hls2
          hasData.2.1 hasData.2.2.down
          (wS.asAtomic (by rw [mkSameLevels, isAtomicClaimHead, headTermIdx_applyArgs]; decide))
          wI.asInstExpr
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
  else if h : index = 66 then -- `appEq`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 66) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 11), hinst0 with
    | [a0, E, n, G, f, g, a, b, A, B, R], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx ∅) rfl rfl)
            have hf := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx {0}) rfl rfl)
            have hg' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx {0}) rfl rfl)
            have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx ∅) rfl rfl)
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx ∅) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular exprSortIdx ∅) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 9) (b := .regular exprSortIdx {0}) rfl rfl)
            have hR := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 10) (b := .regular exprSortIdx ∅) rfl rfl)
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 3) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hna := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 6) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnb := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 7) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 8) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkApp f a) (mkApp g b) R) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G f g (mkPi (.var x) A B), mkEq E n G a b A, mkSubst (.var x) a B R]) rfl
            let ⟨w1, w2, w3⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G f g (mkPi (.var x) A B)) ×
                ElimWitness ctx₀ cur hyps (mkEq E n G a b A) ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a B R) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 .nil)) => (x1, x2, x3)
            let eq1 := w1.asEq
            let eq2 := w2.asEq
            let rStep := elimStepW_appEq hwf hg hx hE hn hG hf hg' ha hb hA hB hR hnG hna hnb hnA
              eq1.2.1.down eq2.2.1.down eq1.2.2 eq2.2.2 w3.asSubst
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 67 then -- `lamEq`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 67) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 10), hinst0 with
    | [a0, E, n, G, A, C, b, d, B, u], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx ∅) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
            have hC := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx {0}) rfl rfl)
            have hd' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx {0}) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular exprSortIdx {0}) rfl rfl)
            have hu := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 9) (b := .regular levelSortIdx ∅) rfl rfl)
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 3) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 4) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnC := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 5) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkLam (.var x) A b) (mkLam (.var x) C d) (mkPi (.var x) A B)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G A C (mkUniv u), mkEq E n (mkPush G (.var x) A) b d B]) rfl
            let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G A C (mkUniv u)) ×
                ElimWitness ctx₀ cur hyps (mkEq E n (mkPush G (.var x) A) b d B) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
            let eq1 := w1.asEq
            let eq2 := w2.asEq
            let rStep := elimStepW_lamEq hwf hg hx hE hn hG hA hC hb hd' hB hu hnG hnA hnC
              eq1.2.1.down eq2.2.1.down eq1.2.2 eq2.2.2
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 68 then -- `piEq`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 68) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 10), hinst0 with
    | [a0, E, n, G, A, C, b, d, u, v], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx ∅) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
            have hC := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx {0}) rfl rfl)
            have hd' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx {0}) rfl rfl)
            have hu := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular levelSortIdx ∅) rfl rfl)
            have hv := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 9) (b := .regular levelSortIdx ∅) rfl rfl)
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 3) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 4) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnC := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 5) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkPi (.var x) A b) (mkPi (.var x) C d) (mkUniv (mkImax u v))) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G A C (mkUniv u), mkEq E n (mkPush G (.var x) A) b d (mkUniv v)]) rfl
            let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G A C (mkUniv u)) ×
                ElimWitness ctx₀ cur hyps (mkEq E n (mkPush G (.var x) A) b d (mkUniv v)) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
            let eq1 := w1.asEq
            let eq2 := w2.asEq
            let rStep := elimStepW_piEq hwf hg hx hE hn hG hA hC hb hd' hu hv hnG hnA hnC
              eq1.2.1.down eq2.2.1.down eq1.2.2 eq2.2.2
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 69 then -- `conv`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 69) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 8), hinst0 with
    | [E, n, G, A, B, a, b, u], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx ∅) rfl rfl)
        have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx ∅) rfl rfl)
        have hu := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular levelSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G a b B) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G A B (mkUniv u), mkEq E n G a b A]) rfl
        let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G A B (mkUniv u)) ×
            ElimWitness ctx₀ cur hyps (mkEq E n G a b A) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
        let eq1 := w1.asEq
        let eq2 := w2.asEq
        have hM1 : cur.length ≤ eq1.1 := eq1.2.1.down
        have hM2 : cur.length ≤ eq2.1 := eq2.2.1.down
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq (max eq1.1 eq2.1) (by omega) (fun base hbase =>
          let r1 := eq1.2.2 base (by omega)
          let r2 := eq2.2.2 base (by omega)
          have hEqU : canonAt base [] (mkUniv u) = mkUniv u := by
            rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun _ h => by simp at h) (by decide) hu]
          have h1u : LChecks (extCtx cur r1.1) hyps r1.2.1
              (mkEq E n (canonAt base [] G) (canonAt base [] A) (canonAt base [] B) (mkUniv u)) :=
            lchecks_eq (by rw [hEqU]) r1.2.2.down
          let k := max (max r1.1 r2.1) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf A) (max (binderDepthOf B) (max (binderDepthOf a) (binderDepthOf b)))))
          Sigma.mk k (Sigma.mk (.theoremApp convAxIdx
              [E, n, canonAt base [] G, canonAt base [] A, canonAt base [] B, canonAt base [] a, canonAt base [] b, u]
              [r1.2.1, r2.2.1])
            ⟨check_conv (hE.weakenContext _) (hn.weakenContext _)
              (canonAt_hasType_scope hwf (by omega) (by omega) hG)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hB)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb)
              (hu.weakenContext _)
              (extCtx_lchecks_mono (by omega) h1u) (extCtx_lchecks_mono (by omega) r2.2.2.down)⟩)))
  else if h : index = 70 then -- `beta`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 70) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 10), hinst0 with
    | [a0, E, n, G, A, a, b, B, r, T], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx ∅) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
            have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx {0}) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx {0}) rfl rfl)
            have hr := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular exprSortIdx ∅) rfl rfl)
            have hT := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 9) (b := .regular exprSortIdx ∅) rfl rfl)
            have hnG := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 3) (s_b := exprSortIdx) (s_r := scopeSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 4) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hna := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 5) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkApp (mkLam (.var x) A b) a) r T) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n (mkPush G (.var x) A) b b B, mkEq E n G a a A, mkSubst (.var x) a b r, mkSubst (.var x) a B T]) rfl
            let ⟨w1, w2, w3, w4⟩ : ElimWitness ctx₀ cur hyps (mkEq E n (mkPush G (.var x) A) b b B) ×
                ElimWitness ctx₀ cur hyps (mkEq E n G a a A) ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a b r) ×
                ElimWitness ctx₀ cur hyps (mkSubst (.var x) a B T) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 (.cons x4 .nil))) => (x1, x2, x3, x4)
            let eq1 := w1.asEq
            let eq2 := w2.asEq
            let rStep := elimStepW_beta hwf hg hx hE hn hG hA ha hb hB hr hT hnG hnA hna
              eq1.2.1.down eq2.2.1.down eq1.2.2 eq2.2.2 w3.asSubst w4.asSubst
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 71 then -- `eta`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 71) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 7), hinst0 with
    | [a0, E, n, G, A, f, B], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hx : cur[x]? = some (.bound exprSortIdx) := by
              cases admissible_fits_at hinst0.admissible (p := 0) (b := .bound exprSortIdx) rfl rfl with | bound hb => exact hb
            have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular worldSortIdx ∅) rfl rfl)
            have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular numSortIdx ∅) rfl rfl)
            have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular scopeSortIdx {0}) rfl rfl)
            have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
            have hf := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
            have hB := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx {0}) rfl rfl)
            have hnA := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 4) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hnf := admissible_dv_bound_regular hg hinst0.admissible (i := 0) (j := 5) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := ∅) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G (mkLam (.var x) A (mkApp f (.var x))) f (mkPi (.var x) A B)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G f f (mkPi (.var x) A B)]) rfl
            let w0 := match hhypsEq ▸ premsW with | .cons w .nil => w
            let eq0 := w0.asEq
            let rStep := elimStepW_eta hwf hg hx hE hn hG hA hf hB hnA hnf eq0.2.1.down eq0.2.2
            ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 72 then -- `proofIrrel`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 72) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 6), hinst0 with
    | [E, n, G, p, h', kE], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have hp := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx ∅) rfl rfl)
        have hh := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
        have hkE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G h' kE p) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G p p (mkUniv (.term baseTermIdx)), mkEq E n G h' h' p, mkEq E n G kE kE p]) rfl
        let ⟨w1, w2, w3⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G p p (mkUniv (.term baseTermIdx))) ×
            ElimWitness ctx₀ cur hyps (mkEq E n G h' h' p) ×
            ElimWitness ctx₀ cur hyps (mkEq E n G kE kE p) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 .nil)) => (x1, x2, x3)
        let eq1 := w1.asEq
        let eq2 := w2.asEq
        let eq3 := w3.asEq
        have hM1 : cur.length ≤ eq1.1 := eq1.2.1.down
        have hM2 : cur.length ≤ eq2.1 := eq2.2.1.down
        have hM3 : cur.length ≤ eq3.1 := eq3.2.1.down
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq (max eq1.1 (max eq2.1 eq3.1)) (by omega) (fun base hbase =>
          let r1 := eq1.2.2 base (by omega)
          let r2 := eq2.2.2 base (by omega)
          let r3 := eq3.2.2 base (by omega)
          have hEqB : canonAt base [] (mkUniv (.term baseTermIdx)) = mkUniv (.term baseTermIdx) := by
            rw [canonAt_mkUniv]; rfl
          have h1b : LChecks (extCtx cur r1.1) hyps r1.2.1
              (mkEq E n (canonAt base [] G) (canonAt base [] p) (canonAt base [] p) (mkUniv (.term baseTermIdx))) :=
            lchecks_eq (by rw [hEqB]) r1.2.2.down
          let k := max (max r1.1 (max r2.1 r3.1)) (base - cur.length + max (binderDepthOf G) (max (binderDepthOf p) (max (binderDepthOf h') (binderDepthOf kE))))
          Sigma.mk k (Sigma.mk (.theoremApp proofIrrelAxIdx
              [E, n, canonAt base [] G, canonAt base [] p, canonAt base [] h', canonAt base [] kE]
              [r1.2.1, r2.2.1, r3.2.1])
            ⟨check_proofIrrel (hE.weakenContext _) (hn.weakenContext _)
              (canonAt_hasType_scope hwf (by omega) (by omega) hG)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hp)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hh)
              (canonAt_hasType_expr (d := base) (k := k) (env := []) hwf (by omega) (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hkE)
              (extCtx_lchecks_mono (by omega) h1b)
              (extCtx_lchecks_mono (by omega) r2.2.2.down)
              (extCtx_lchecks_mono (by omega) r3.2.2.down)⟩)))
  else if h : index = 73 then -- `extra`
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 73) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 11), hinst0 with
    | [E, n, G, kNum, a, b, T, l, r, A, ls], _, hinst0 =>
        have hE := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 0) (b := .regular worldSortIdx ∅) rfl rfl)
        have hn := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 1) (b := .regular numSortIdx ∅) rfl rfl)
        have hG := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 2) (b := .regular scopeSortIdx ∅) rfl rfl)
        have hkN := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular numSortIdx ∅) rfl rfl)
        have hl := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx ∅) rfl rfl)
        have hr := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular exprSortIdx ∅) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 9) (b := .regular exprSortIdx ∅) rfl rfl)
        have hls := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 10) (b := .regular levelsSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G l r A) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEquation E kNum a b T, mkSameLevels n kNum ls ls, mkInstExpr ls a l, mkInstExpr ls b r, mkInstExpr ls T A]) rfl
        let ⟨wEq, wS, wL, wR, wT⟩ : ElimWitness ctx₀ cur hyps (mkEquation E kNum a b T) ×
            ElimWitness ctx₀ cur hyps (mkSameLevels n kNum ls ls) ×
            ElimWitness ctx₀ cur hyps (mkInstExpr ls a l) ×
            ElimWitness ctx₀ cur hyps (mkInstExpr ls b r) ×
            ElimWitness ctx₀ cur hyps (mkInstExpr ls T A) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 (.cons x4 (.cons x5 .nil)))) => (x1, x2, x3, x4, x5)
        let eqData := wEq.asEquation
        let rStep := elimStepW_extra hwf hg hcur hE hn hG hkN hl hr hA hls
          eqData.2.2.2.1 eqData.2.2.2.2.down
          (wS.asAtomic (by rw [mkSameLevels, isAtomicClaimHead, headTermIdx_applyArgs]; decide))
          wL.asInstExpr wR.asInstExpr wT.asInstExpr
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq rStep.1 rStep.2.1.down rStep.2.2)
  else False.elim (by omega)

def elimW_alphaAxioms {ctx₀ cur : Context} {hyps : List Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature cur) (hg : GroundRegular cur)
    {index : Nat} {decl : TheoremDecl} {args : List Preterm} {inst : TheoremInstance}
    (hlo : 74 ≤ index) (hhi : index < 82)
    (hsig : leanAlphaTheory.theoremSignature index = some decl)
    (hinst : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur decl args inst)
    (htyConcl : LHasType cur inst.conclusion claimSortIdx)
    (premsW : ElimList ctx₀ cur hyps inst.hypotheses) :
    ElimWitness ctx₀ cur hyps inst.conclusion :=
  if h : index = 74 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 74) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 1), hinst0 with
    | [a], _, hinst0 =>
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha a a) rfl
        ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_refl a))
  else if h : index = 75 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 75) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 3), hinst0 with
    | [a, b, c], _, hinst0 =>
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha a c) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkAlpha a b, mkAlpha b c]) rfl
        let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkAlpha a b) × ElimWitness ctx₀ cur hyps (mkAlpha b c) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_trans w1.asAlpha w2.asAlpha))
  else if h : index = 76 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 76) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 4), hinst0 with
    | [f, g, a, b], _, hinst0 =>
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha (mkApp f a) (mkApp g b)) rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkAlpha f g, mkAlpha a b]) rfl
        let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkAlpha f g) × ElimWitness ctx₀ cur hyps (mkAlpha a b) :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
        ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_mkApp w1.asAlpha w2.asAlpha))
  else if h : index = 77 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 77) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, A, B, b, d], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha (mkLam (.var x) A b) (mkLam (.var x) B d)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkAlpha A B, mkAlpha b d]) rfl
            let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkAlpha A B) × ElimWitness ctx₀ cur hyps (mkAlpha b d) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_mkLam w1.asAlpha w2.asAlpha))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 78 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 78) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, A, B, b, d], _, hinst0 =>
        match a0, hinst0 with
        | .var x, hinst0 =>
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha (mkPi (.var x) A b) (mkPi (.var x) B d)) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkAlpha A B, mkAlpha b d]) rfl
            let ⟨w1, w2⟩ : ElimWitness ctx₀ cur hyps (mkAlpha A B) × ElimWitness ctx₀ cur hyps (mkAlpha b d) :=
              match hhypsEq ▸ premsW with | .cons x1 (.cons x2 .nil) => (x1, x2)
            ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_mkPi w1.asAlpha w2.asAlpha))
        | .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 79 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 79) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, a1, A, b, b'], _, hinst0 =>
        match a0, a1, hinst0 with
        | .var x, .var y, hinst0 =>
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx {0}) rfl rfl)
            have hnyb := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 3) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := {0}) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha (mkLam (.var x) A b) (mkLam (.var y) A b')) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkSubst (.var x) (.var y) b b']) rfl
            let w0 := match hhypsEq ▸ premsW with | .cons x1 .nil => x1
            ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_mkLam_of_substRel hwf hb hnyb w0.asSubst))
        | .term _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 80 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 80) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 5), hinst0 with
    | [a0, a1, A, b, b'], _, hinst0 =>
        match a0, a1, hinst0 with
        | .var x, .var y, hinst0 =>
            have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx {0}) rfl rfl)
            have hnyb := admissible_dv_bound_regular hg hinst0.admissible (i := 1) (j := 3) (s_b := exprSortIdx) (s_r := exprSortIdx) (deps := {0}) rfl rfl rfl rfl (by simp)
            have hconcl := substitutes_of_eval hinst0.conclusion (r := mkAlpha (mkPi (.var x) A b) (mkPi (.var y) A b')) rfl
            have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkSubst (.var x) (.var y) b b']) rfl
            let w0 := match hhypsEq ▸ premsW with | .cons x1 .nil => x1
            ElimWitness.mk htyConcl (hconcl.symm ▸ .alpha (canonEq_mkPi_of_substRel hwf hb hnyb w0.asSubst))
        | .term _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .app _ _, _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 0) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .term _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
        | .var _, .app _ _, hinst0 => False.elim (absurd_bound_nonvar hinst0.admissible (p := 1) (s := exprSortIdx) rfl rfl (by intro _ h'; cases h'))
  else if h : index = 81 then
    have hinst0 : TheoremDecl.Instantiates leanAlphaTheory.termSignature cur (axDecl 81) args inst :=
      (eq_axDecl (h ▸ hsig)) ▸ hinst
    match args, inst_args_len hinst0 (n := 9), hinst0 with
    | [E, n, G, a, b, a', b', A, A'], _, hinst0 =>
        have ha := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 3) (b := .regular exprSortIdx ∅) rfl rfl)
        have hb := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 4) (b := .regular exprSortIdx ∅) rfl rfl)
        have ha' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 5) (b := .regular exprSortIdx ∅) rfl rfl)
        have hb' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 6) (b := .regular exprSortIdx ∅) rfl rfl)
        have hA := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 7) (b := .regular exprSortIdx ∅) rfl rfl)
        have hA' := fitsBinder_regular_hasType (admissible_fits_at hinst0.admissible (p := 8) (b := .regular exprSortIdx ∅) rfl rfl)
        have hconcl := substitutes_of_eval hinst0.conclusion (r := mkEq E n G a' b' A') rfl
        have hhypsEq := substituteList_of_eval hinst0.hypotheses (rs := [mkEq E n G a b A, mkAlpha a a', mkAlpha b b', mkAlpha A A']) rfl
        let ⟨wEq, wa, wb, wA⟩ : ElimWitness ctx₀ cur hyps (mkEq E n G a b A) ×
            ElimWitness ctx₀ cur hyps (mkAlpha a a') ×
            ElimWitness ctx₀ cur hyps (mkAlpha b b') ×
            ElimWitness ctx₀ cur hyps (mkAlpha A A') :=
          match hhypsEq ▸ premsW with | .cons x1 (.cons x2 (.cons x3 (.cons x4 .nil))) => (x1, x2, x3, x4)
        let eq0 := wEq.asEq
        have hM : cur.length ≤ eq0.1 := eq0.2.1.down
        have hca := wa.asAlpha
        have hcb := wb.asAlpha
        have hcA := wA.asAlpha
        ElimWitness.mk htyConcl (hconcl.symm ▸ .eq eq0.1 hM (fun base hbase =>
          let r0 := eq0.2.2 base hbase
          Sigma.mk r0.1 (Sigma.mk r0.2.1 ⟨by
            rw [← hca base (varsBelow_mono (by omega) ha.varsBelow) (varsBelow_mono (by omega) ha'.varsBelow),
                ← hcb base (varsBelow_mono (by omega) hb.varsBelow) (varsBelow_mono (by omega) hb'.varsBelow),
                ← hcA base (varsBelow_mono (by omega) hA.varsBelow) (varsBelow_mono (by omega) hA'.varsBelow)]
            exact r0.2.2.down⟩)))
  else False.elim (by omega)

/-- `Type`-valued syntactic inversion of `WorldHypReady ctx₀ e`. -/
inductive WorldHypShape (ctx₀ : Context) : Preterm → Type where
  | has {E c k A : Preterm} :
      LHasType ctx₀ E worldSortIdx → LHasType ctx₀ c nameSortIdx →
      LHasType ctx₀ k numSortIdx → InstReady ctx₀ A →
      WorldHypShape ctx₀ (mkHas E c k A)
  | equation {E k a b T : Preterm} :
      LHasType ctx₀ E worldSortIdx → LHasType ctx₀ k numSortIdx →
      InstReady ctx₀ a → InstReady ctx₀ b → InstReady ctx₀ T →
      WorldHypShape ctx₀ (mkEquation E k a b T)

def worldHypShapeOf {ctx₀ : Context} (e : Preterm) (hr : WorldHypReady ctx₀ e) :
    WorldHypShape ctx₀ e :=
  match hsp : splitTermArgs e with
  | none => False.elim (by
      cases hr with
      | has => rw [mkHas, splitTermArgs_applyArgs] at hsp; cases hsp
      | equation => rw [mkEquation, splitTermArgs_applyArgs] at hsp; cases hsp)
  | some (tid, xs) =>
      if hlen4 : xs.length = 4 then
        match xs, hlen4, hsp with
        | [E, c, k, A], _, hsp =>
            if htid : tid = hasTermIdx then
              have hEq : e = mkHas E c k A := by rw [applyArgs_of_splitTermArgs hsp, htid]; rfl
              have ⟨hE, hc, hk, hA⟩ : LHasType ctx₀ E worldSortIdx ∧ LHasType ctx₀ c nameSortIdx ∧
                  LHasType ctx₀ k numSortIdx ∧ InstReady ctx₀ A := by
                rw [hEq] at hr
                cases hr with
                | has h1 h2 h3 h4 => exact ⟨h1, h2, h3, h4⟩
              hEq.symm ▸ .has hE hc hk hA
            else
              False.elim (by
                have hEq := applyArgs_of_splitTermArgs hsp
                cases hr with
                | has => exact htid (applyArgs_term_inj hEq).1.symm
                | equation =>
                    have := congrArg List.length (applyArgs_term_inj hEq).2
                    simp at this)
      else if hlen5 : xs.length = 5 then
        match xs, hlen5, hsp with
        | [E, k, a, b, T], _, hsp =>
            if htid : tid = equationTermIdx then
              have hEq : e = mkEquation E k a b T := by rw [applyArgs_of_splitTermArgs hsp, htid]; rfl
              have ⟨hE, hk, ha, hb, hT⟩ : LHasType ctx₀ E worldSortIdx ∧ LHasType ctx₀ k numSortIdx ∧
                  InstReady ctx₀ a ∧ InstReady ctx₀ b ∧ InstReady ctx₀ T := by
                rw [hEq] at hr
                cases hr with
                | equation h1 h2 h3 h4 h5 => exact ⟨h1, h2, h3, h4, h5⟩
              hEq.symm ▸ .equation hE hk ha hb hT
            else
              False.elim (by
                have hEq := applyArgs_of_splitTermArgs hsp
                cases hr with
                | has =>
                    have := congrArg List.length (applyArgs_term_inj hEq).2
                    simp at this
                | equation => exact htid (applyArgs_term_inj hEq).1.symm)
      else
        False.elim (by
          cases hr with
          | has => rw [mkHas, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen4 rfl
          | equation => rw [mkEquation, splitTermArgs_applyArgs] at hsp; cases hsp; exact hlen5 rfl)

mutual
/-- **Constructive `AlphaDeriv` elimination on `leanAlphaTheory`**: computes a `Type`-valued
`ElimWitness` (carrying checked `ProofWitness` generators) from any `AlphaDeriv`. -/
def elimAlphaDeriv {ctx₀ : Context} {hyps : List Preterm}
    (hwf₀ : Context.WellFormed leanAlphaTheory.sortSignature ctx₀)
    (hg₀ : GroundRegular ctx₀)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx₀ h) :
    {ctx : Context} → {c : Preterm} →
    AlphaDeriv leanAlphaTheory ctx hyps c →
    (m : Nat) → ctx = extCtx ctx₀ m →
    ElimWitness ctx₀ (extCtx ctx₀ m) hyps c
  | _, _, .hyp idx hlt, m, _ =>
      have hg := extCtx_groundRegular hg₀ m
      have hhr := hhyps (hyps[idx]'hlt) (List.getElem_mem hlt)
      match hEq : hyps[idx]'hlt, worldHypShapeOf (hyps[idx]'hlt) hhr with
      | _, .has hE hc hk hA =>
          have hty := (derives_hasType_claim_of_worldHyp (WorldHypReady.has hE hc hk hA)).weakenContext
            (List.replicate m (.bound exprSortIdx))
          ElimWitness.mk hty (.has _ idx hlt ⟨⟨hA, alphaEq_refl_of_hasType hg (hA.hasType.weakenContext _), hEq⟩⟩)
      | _, .equation hE hk ha hb hT =>
          have hty := (derives_hasType_claim_of_worldHyp (WorldHypReady.equation hE hk ha hb hT)).weakenContext
            (List.replicate m (.bound exprSortIdx))
          ElimWitness.mk hty (.equation _ _ _ idx hlt ⟨⟨ha, hb, hT,
            alphaEq_refl_of_hasType hg (ha.hasType.weakenContext _),
            alphaEq_refl_of_hasType hg (hb.hasType.weakenContext _),
            alphaEq_refl_of_hasType hg (hT.hasType.weakenContext _), hEq⟩⟩)
  | _, _, @AlphaDeriv.app _ _ _ index decl args inst hsig hinst prems, m, hctx =>
      let cur := extCtx ctx₀ m
      have hwf : Context.WellFormed leanAlphaTheory.sortSignature cur := extCtx_wellFormed hwf₀ m
      have hg : GroundRegular cur := extCtx_groundRegular hg₀ m
      have hinst' : TheoremDecl.Instantiates leanAlphaTheory.termSignature (extCtx ctx₀ m) decl args inst := hctx ▸ hinst
      have htyConcl : LHasType cur inst.conclusion claimSortIdx := theoremDecl_inst_hasType_claim hsig hinst'
      let premsW := elimAlphaDerivList hwf₀ hg₀ hhyps prems m hctx
      if h48 : index < 48 then
        have hmemT : (index, decl) ∈ leanAlphaTheory.theorems := list_lookup_mem hsig
        have hallArgs := leanAlpha_level_axioms_atomic (index, decl) hmemT h48
        have hheads := leanAlpha_level_axioms_heads (index, decl) hmemT h48
        have hheadInstC : isAtomicClaimHead inst.conclusion = true :=
          isAtomicClaimHead_subst hinst'.conclusion hheads.1
        have hallPremHeads : ∀ e ∈ inst.hypotheses, isAtomicClaimHead e = true := by
          intro e he
          have hfa := hinst'.hypotheses
          have hheadHs : decl.hypotheses.all isAtomicClaimHead = true := hheads.2
          generalize decl.hypotheses = hs0 at hfa hheadHs
          generalize inst.hypotheses = hs1 at hfa he
          induction hfa with
          | nil => cases he
          | cons hsub _ ihr =>
              simp only [List.all_cons, Bool.and_eq_true] at hheadHs
              rcases List.mem_cons.mp he with rfl | he'
              · exact isAtomicClaimHead_subst hsub hheadHs.1
              · exact ihr hheadHs.2 he'
        let rList := checksListCombine premsW hallPremHeads
        have hadmK := admissible_weakenContext_atomic hallArgs hinst'.admissible rList.1
        ElimWitness.mk htyConcl (.atomic hheadInstC
          (Sigma.mk rList.1 (Sigma.mk (.theoremApp index args rList.2.1)
            ⟨fireTableAxiom hsig hadmK
              ((Substitution.substituteList_eq_some_iff _ _ _).mpr hinst'.hypotheses)
              ((Preterm.substitute_eq_some_iff _ _ _).mpr hinst'.conclusion)
              rList.2.2.down⟩)))
      else
        have h82 : index < 82 := leanAlpha_theorems_lt_82 (index, _) (list_lookup_mem hsig)
        if h54 : index < 54 then
          elimW_instAxioms (by omega) h54 hsig hinst' htyConcl premsW
        else if h59 : index < 59 then
          elimW_substAxioms hwf hg (by omega) h59 hsig hinst' htyConcl premsW
        else if h74 : index < 74 then
          elimW_eqAxioms hwf hg rfl (by omega) h74 hsig hinst' htyConcl premsW
        else
          elimW_alphaAxioms hwf hg (by omega) h82 hsig hinst' htyConcl premsW
  | _, _, .alpha hα d, m, hctx =>
      (elimAlphaDeriv hwf₀ hg₀ hhyps d m hctx).alphaConv (extCtx_wellFormed hwf₀ m) (hctx ▸ hα)
  | _, _, .dummy s hall hvb d, m, hctx =>
      have hsEq : s = exprSortIdx := (leanAlpha_dummyAllowed_iff s).mp hall
      have hsucc : _ ++ [Binder.bound s] = extCtx ctx₀ (m + 1) := by
        subst hsEq; rw [hctx]; simp [extCtx, List.replicate_succ', List.append_assoc]
      (elimAlphaDeriv hwf₀ hg₀ hhyps d (m + 1) hsucc).peelDummy hg₀ (hctx ▸ hvb)

def elimAlphaDerivList {ctx₀ : Context} {hyps : List Preterm}
    (hwf₀ : Context.WellFormed leanAlphaTheory.sortSignature ctx₀)
    (hg₀ : GroundRegular ctx₀)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx₀ h) :
    {ctx : Context} → {es : List Preterm} →
    AlphaDerivList leanAlphaTheory ctx hyps es →
    (m : Nat) → ctx = extCtx ctx₀ m →
    ElimList ctx₀ (extCtx ctx₀ m) hyps es
  | _, _, .nil, _, _ => .nil
  | _, _, .cons d ds, m, hctx =>
      .cons (elimAlphaDeriv hwf₀ hg₀ hhyps d m hctx) (elimAlphaDerivList hwf₀ hg₀ hhyps ds m hctx)
end

/-! ## Section 4: Top-Level Constructive Extractors & `ctrl2` Control -/

theorem lchecks_ctx_eq {ctx₁ ctx₂ : Context} {hyps : List Preterm} {pf : ProofWitness} {e : Preterm}
    (h : ctx₁ = ctx₂) (hc : LChecks ctx₁ hyps pf e) : LChecks ctx₂ hyps pf e :=
  h ▸ hc

theorem hasType_ctx_eq {ctx₁ ctx₂ : Context} {e : Preterm} {s : Nat}
    (h : ctx₁ = ctx₂) (ht : LHasType ctx₁ e s) : LHasType ctx₂ e s :=
  h ▸ ht

theorem alphaEq_ctx_eq {ctx₁ ctx₂ : Context} {e₁ e₂ : Preterm}
    (h : ctx₁ = ctx₂) (hα : LAlphaEq ctx₁ e₁ e₂) : LAlphaEq ctx₂ e₁ e₂ :=
  h ▸ hα

/-- Any expression witnessing `InstExprW` becomes `InstReady` after canonicalizing binders via `canonAt`. -/
theorem instReady_of_canonAt_instExprW {ctx : Context} {hyps : List Preterm} {ls : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    {k : Nat} {ρ : List (Nat × Nat)} {a b : Preterm}
    (iw : InstExprW ctx hyps ls ρ a b) :
    ∀ {d : Nat} {env : List (Nat × Nat)},
      ctx.length ≤ d →
      (∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, (extCtx ctx k)[p.2]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, p.2 < d) →
      Preterm.VarsBelow d a →
      d + binderDepthOf a ≤ ctx.length + k →
      InstReady (extCtx ctx k) (canonAt d env a) := by
  induction iw with
  | @var ρ i j hi _ _ =>
      intro d env hd henvSrc henvTgt henvLt hvb hdk
      clear hd henvSrc henvLt hvb hdk
      rw [canonAt_var]
      have hiK : (extCtx ctx k)[i]? = some (.bound exprSortIdx) := by
        rw [extCtx_getElem?_lt (List.getElem?_eq_some_iff.mp hi).1]; exact hi
      have hsub : (extCtx ctx k)[substEnv env i]? = some (.bound exprSortIdx) := by
        induction env with
        | nil => simpa [substEnv] using hiK
        | cons p ps ihp =>
            simp only [substEnv]
            split
            · exact henvTgt p List.mem_cons_self
            · exact ihp (fun q hq => henvTgt q (List.mem_cons_of_mem _ hq))
      exact .var hsub
  | univ hl₁ _ _ =>
      intro d env _ henvSrc _ _ _ _
      rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hl₁]
      exact .univ (hl₁.weakenContext _)
  | const hc hxs _ _ =>
      intro d env _ henvSrc _ _ _ _
      rw [canonAt_mkConst,
        canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hc,
        canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hxs]
      exact .const (hc.weakenContext _) (hxs.weakenContext _)
  | @app _ f₁ _ a₁ _ _ _ ihf iha =>
      intro d env hd henvSrc henvTgt henvLt hvb hdk
      rw [canonAt_mkApp]
      have hbd := binderDepthOf_mkApp f₁ a₁
      exact .app
        (ihf hd henvSrc henvTgt henvLt hvb.1.2 (by omega))
        (iha hd henvSrc henvTgt henvLt hvb.2 (by omega))
  | @lam _ x _ A₁ _ b₁ _ hx _ _ _ ihA ihb =>
      intro d env hd henvSrc henvTgt henvLt hvb hdk
      rw [canonAt_mkLam]
      have hbd := binderDepthOf_mkLam x A₁ b₁
      have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) :=
        extCtx_getElem?_ge hd (by omega)
      have hvbA : Preterm.VarsBelow d A₁ := hvb.1.2
      have hnotD : ¬ Preterm.Occurs d (canonAt (d + 1) env A₁) := by
        intro hoc
        obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (Nat.lt_succ_self d) hoc
        have hlt : i < d := by
          by_contra hge; exact not_occurs_of_varsBelow (by omega) hvbA hi
        have hlt2 : substEnv env i < d := substEnv_lt hlt henvLt
        omega
      exact .lam hdK hnotD
        (ihA (by omega) henvSrc henvTgt (fun p hp => Nat.lt_succ_of_lt (henvLt p hp))
          (varsBelow_mono (Nat.le_succ d) hvbA) (by omega))
        (ihb (by omega)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hdK; exact henvTgt p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
          (varsBelow_mono (Nat.le_succ d) hvb.2) (by omega))
  | @pi _ x _ A₁ _ b₁ _ hx _ _ _ ihA ihb =>
      intro d env hd henvSrc henvTgt henvLt hvb hdk
      rw [canonAt_mkPi]
      have hbd := binderDepthOf_mkPi x A₁ b₁
      have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) :=
        extCtx_getElem?_ge hd (by omega)
      have hvbA : Preterm.VarsBelow d A₁ := hvb.1.2
      have hnotD : ¬ Preterm.Occurs d (canonAt (d + 1) env A₁) := by
        intro hoc
        obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (Nat.lt_succ_self d) hoc
        have hlt : i < d := by
          by_contra hge; exact not_occurs_of_varsBelow (by omega) hvbA hi
        have hlt2 : substEnv env i < d := substEnv_lt hlt henvLt
        omega
      exact .pi hdK hnotD
        (ihA (by omega) henvSrc henvTgt (fun p hp => Nat.lt_succ_of_lt (henvLt p hp))
          (varsBelow_mono (Nat.le_succ d) hvbA) (by omega))
        (ihb (by omega)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hdK; exact henvTgt p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
          (varsBelow_mono (Nat.le_succ d) hvb.2) (by omega))

theorem replaceVar_replaceVar_fresh {x z : Nat} {a e : Preterm} (hnz : ¬ Preterm.Occurs z e) :
    replaceVar z a (replaceVar x (.var z) e) = replaceVar x a e := by
  induction e with
  | var i =>
      have hiz : i ≠ z := fun h => hnz (h ▸ .var)
      by_cases hix : i = x <;> simp [replaceVar, hix, hiz]
  | term _ => rfl
  | app f u ihf ihu =>
      simp only [replaceVar, ihf (fun h => hnz (.function h)), ihu (fun h => hnz (.argument h))]

theorem lookupPair_substEnv_of_fresh {env : List (Nat × Nat)} {m d : Nat}
    (hmd : m ≤ d)
    (henv : ∀ p ∈ env, p.2 < d)
    (hnd : ∀ i < m, lookupPair env i (substEnv env i)) :
    ∀ x i, i < m → lookupPair ((x, d) :: env) i (substEnv ((x, d) :: env) i) := by
  intro x i hi
  by_cases hix : i = x
  · subst hix; simp only [substEnv, beq_self_eq_true, ↓reduceIte]; exact Or.inl ⟨rfl, rfl⟩
  · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
    have hlt : substEnv env i < d := substEnv_lt (by omega) henv
    exact Or.inr ⟨hix, by omega, hnd i hi⟩

/-- Structural alpha-equivalence between any well-typed `expr` and its `canonAt d env` image. -/
theorem alphaEqUnder_canonAt_expr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {d k : Nat} {env : List (Nat × Nat)} {e : Preterm}
    (hd : ctx.length ≤ d)
    (henvSrc : ∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx))
    (henvTgt : ∀ p ∈ env, (extCtx ctx k)[p.2]? = some (.bound exprSortIdx))
    (henvLt : ∀ p ∈ env, p.2 < d)
    (hlp : ∀ i < ctx.length, lookupPair env i (substEnv env i))
    (hdk : d + binderDepthOf e ≤ ctx.length + k)
    (ht : LHasType ctx e exprSortIdx) :
    LAlphaEqUnder (extCtx ctx k) env e (canonAt d env e) := by
  suffices ∀ n (e : Preterm) (d : Nat) (env : List (Nat × Nat)),
      pretermSize e ≤ n → ctx.length ≤ d →
      (∀ p ∈ env, ctx[p.1]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, (extCtx ctx k)[p.2]? = some (.bound exprSortIdx)) →
      (∀ p ∈ env, p.2 < d) →
      (∀ i < ctx.length, lookupPair env i (substEnv env i)) →
      d + binderDepthOf e ≤ ctx.length + k →
      LHasType ctx e exprSortIdx →
      LAlphaEqUnder (extCtx ctx k) env e (canonAt d env e) from
    this (pretermSize e) e d env (Nat.le_refl _) hd henvSrc henvTgt henvLt hlp hdk ht
  intro n
  induction n with
  | zero => intro e _ _ hsz; cases e <;> simp [pretermSize] at hsz
  | succ n ih =>
      intro e d env hsz hd henvSrc henvTgt henvLt hlp hdk ht
      have hwfK := extCtx_wellFormed hwf k
      have hgK := extCtx_groundRegular hg k
      rcases hasType_expr_inv ht with
        ⟨x, b, rfl, hx, hbs⟩ |
        ⟨l, rfl, hl⟩ |
        ⟨c, ls, rfl, hc, hls⟩ |
        ⟨f, a, rfl, hf, ha⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩ |
        ⟨x, A, b, rfl, hx, hA, hb⟩
      · have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
        cases b with
        | bound s =>
            simp only [Binder.sort] at hbs; subst hbs
            have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by
              rw [extCtx_getElem?_lt hxlt]; exact hx
            have hyK : (extCtx ctx k)[substEnv env x]? = some (.bound exprSortIdx) := by
              clear hlp hdk hd hsz henvSrc henvLt
              induction env with
              | nil => simpa [substEnv] using hxK
              | cons p ps ihp =>
                  simp only [substEnv]
                  split
                  · exact henvTgt p List.mem_cons_self
                  · exact ihp (fun q hq => henvTgt q (List.mem_cons_of_mem _ hq))
            rw [canonAt_var]
            exact .bvar hxK hyK (hlp x hxlt)
        | regular s deps =>
            simp only [Binder.sort] at hbs; subst hbs
            have hse : substEnv env x = x := by
              clear hlp hdk hd hsz henvTgt henvLt
              induction env with
              | nil => rfl
              | cons p ps ihp =>
                  have hne : x ≠ p.1 := by
                    intro hEq; subst hEq
                    have h1 := henvSrc p List.mem_cons_self
                    rw [hx] at h1; cases h1
                  simp only [substEnv, beq_iff_eq, hne, ↓reduceIte]
                  exact ihp (fun q hq => henvSrc q (List.mem_cons_of_mem _ hq))
            have hdeps : deps = ∅ := hg _ (List.mem_of_getElem? hx) _ _ rfl
            subst hdeps
            have hxK : (extCtx ctx k)[x]? = some (.regular exprSortIdx ∅) := by
              rw [extCtx_getElem?_lt hxlt]; exact hx
            rw [canonAt_var, hse]
            exact .rvar hxK (fun y hy => by simp [boundDeps_empty] at hy)
      · rw [canonAt_mkUniv, canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hl]
        have hrl := alphaEqUnder_refl_of_atomic (ρ := env) hwfK hgK (by decide) (hl.weakenContext _)
        exact .term td_univ rfl rfl (fun p _ hp => by rcases p with _ | p <;> simp at hp)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using hrl
            · simp at hp)
      · rw [canonAt_mkConst,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hc,
          canonAt_of_atomic hwf (fun p hp => ⟨exprSortIdx, henvSrc p hp⟩) (by decide) hls]
        have hrc := alphaEqUnder_refl_of_atomic (ρ := env) hwfK hgK (by decide) (hc.weakenContext _)
        have hrls := alphaEqUnder_refl_of_atomic (ρ := env) hwfK hgK (by decide) (hls.weakenContext _)
        exact .term td_const rfl rfl (fun p _ hp => by rcases p with _ | _ | p <;> simp at hp)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using hrc
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using hrls
            · simp at hp)
      · rw [canonAt_mkApp]
        have hbd := binderDepthOf_mkApp f a
        have hszf : pretermSize f ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
        have hsza : pretermSize a ≤ n := by simp [mkApp, Preterm.applyArgs, pretermSize] at hsz; omega
        have ihf := ih f d env hszf hd henvSrc henvTgt henvLt hlp (by omega) hf
        have iha := ih a d env hsza hd henvSrc henvTgt henvLt hlp (by omega) ha
        exact .term td_app rfl rfl (fun p _ hp => by rcases p with _ | _ | p <;> simp at hp)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using ihf
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using iha
            · simp at hp)
      · rw [canonAt_mkLam]
        have hbd := binderDepthOf_mkLam x A b
        have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
        have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
        have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
        have hszA : pretermSize A ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
        have hszb : pretermSize b ≤ n := by simp [mkLam, Preterm.applyArgs, pretermSize] at hsz; omega
        have ihA := ih A (d + 1) env hszA (by omega) henvSrc henvTgt
          (fun p hp => Nat.lt_succ_of_lt (henvLt p hp)) hlp (by omega) hA
        have ihb := ih b (d + 1) ((x, d) :: env) hszb (by omega)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hdK; exact henvTgt p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
          (lookupPair_substEnv_of_fresh hd henvLt hlp x)
          (by omega) hb
        exact .term td_lam rfl rfl
          (fun p s hp => by
            rcases p with _ | _ | _ | p <;> simp at hp
            subst hp; exact ⟨x, d, rfl, rfl, hxK, hdK⟩)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using ihA
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              rw [boundDeps_lam] at hext
              simp only [extractBoundPairs, List.getElem?_cons_zero, Bind.bind, Option.bind, Option.some.injEq] at hext
              subst hext; simpa using ihb
            · simp at hp)
      · rw [canonAt_mkPi]
        have hbd := binderDepthOf_mkPi x A b
        have hxlt : x < ctx.length := (List.getElem?_eq_some_iff.mp hx).1
        have hxK : (extCtx ctx k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
        have hdK : (extCtx ctx k)[d]? = some (.bound exprSortIdx) := extCtx_getElem?_ge hd (by omega)
        have hszA : pretermSize A ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
        have hszb : pretermSize b ≤ n := by simp [mkPi, Preterm.applyArgs, pretermSize] at hsz; omega
        have ihA := ih A (d + 1) env hszA (by omega) henvSrc henvTgt
          (fun p hp => Nat.lt_succ_of_lt (henvLt p hp)) hlp (by omega) hA
        have ihb := ih b (d + 1) ((x, d) :: env) hszb (by omega)
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hx; exact henvSrc p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact hdK; exact henvTgt p hp')
          (fun p hp => by rcases List.mem_cons.mp hp with rfl | hp'; exact Nat.lt_succ_self d; exact Nat.lt_succ_of_lt (henvLt p hp'))
          (lookupPair_substEnv_of_fresh hd henvLt hlp x)
          (by omega) hb
        exact .term td_pi rfl rfl
          (fun p s hp => by
            rcases p with _ | _ | _ | p <;> simp at hp
            subst hp; exact ⟨x, d, rfl, rfl, hxK, hdK⟩)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | _ | _ | p
            · simp at hp
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa using ihA
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              rw [boundDeps_lam] at hext
              simp only [extractBoundPairs, List.getElem?_cons_zero, Bind.bind, Option.bind, Option.some.injEq] at hext
              subst hext; simpa using ihb
            · simp at hp)

theorem alphaEq_canonAt_expr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {d k : Nat} {e : Preterm}
    (hd : ctx.length ≤ d) (hdk : d + binderDepthOf e ≤ ctx.length + k)
    (ht : LHasType ctx e exprSortIdx) :
    LAlphaEq (extCtx ctx k) e (canonAt d [] e) :=
  alphaEqUnder_canonAt_expr hwf hg hd (fun _ h => by simp at h) (fun _ h => by simp at h)
    (fun _ h => by simp at h) (fun _ _ => rfl) hdk ht

theorem alphaEq_canonAt_scope {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {d k : Nat} {G : Preterm}
    (hd : ctx.length ≤ d) (hdk : d + binderDepthOf G ≤ ctx.length + k)
    (ht : LHasType ctx G scopeSortIdx) :
    LAlphaEq (extCtx ctx k) G (canonAt d [] G) := by
  suffices ∀ n (G : Preterm), pretermSize G ≤ n →
      d + binderDepthOf G ≤ ctx.length + k → LHasType ctx G scopeSortIdx →
      LAlphaEq (extCtx ctx k) G (canonAt d [] G) from
    this (pretermSize G) G (Nat.le_refl _) hdk ht
  intro n
  induction n with
  | zero => intro G hsz; cases G <;> simp [pretermSize] at hsz
  | succ n ih =>
      intro G hsz hdk ht
      rcases hasType_scope_inv ht with ⟨i, b, rfl, hi, hbs⟩ | rfl | ⟨G', x, A, rfl, hG', hx, hA⟩
      · have hilt : i < ctx.length := (List.getElem?_eq_some_iff.mp hi).1
        rw [canonAt_var]; simp only [substEnv]
        cases b with
        | bound s =>
            simp only [Binder.sort] at hbs; subst hbs
            have hiK : (extCtx ctx k)[i]? = some (.bound scopeSortIdx) := by rw [extCtx_getElem?_lt hilt]; exact hi
            exact .bvar hiK hiK rfl
        | regular s deps =>
            simp only [Binder.sort] at hbs; subst hbs
            have hdeps : deps = ∅ := hg _ (List.mem_of_getElem? hi) _ _ rfl
            subst hdeps
            have hiK : (extCtx ctx k)[i]? = some (.regular scopeSortIdx ∅) := by rw [extCtx_getElem?_lt hilt]; exact hi
            exact .rvar hiK (fun _ h => by simp [boundDeps_empty] at h)
      · rw [canonAt_mkEmpty]
        exact .term (args₁ := []) (args₂ := []) td_empty rfl rfl
          (fun p _ hp => by cases p <;> simp at hp)
          (fun p _ _ _ _ _ hp => by cases p <;> simp at hp)
      · rw [canonAt_mkPush]
        have hbd := binderDepthOf_mkPush G' x A
        have hszG : pretermSize G' ≤ n := by simp [mkPush, Preterm.applyArgs, pretermSize] at hsz; omega
        have ihG := ih G' hszG (by omega) hG'
        have ihx := alphaEq_canonAt_expr (k := k) hwf hg hd (by omega) hx
        have ihA := alphaEq_canonAt_expr (k := k) hwf hg hd (by omega) hA
        exact .term td_push rfl rfl
          (fun p _ hp => by rcases p with _ | _ | _ | p <;> simp at hp)
          (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
            rcases p with _ | _ | _ | p
            · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa [LAlphaEq, AlphaEq] using ihG
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa [LAlphaEq, AlphaEq] using ihx
            · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
              obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
              simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
              simpa [LAlphaEq, AlphaEq] using ihA
            · simp at hp)

theorem alphaEq_of_canonEq {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {d k : Nat} {e₁ e₂ : Preterm}
    (hd : ctx.length ≤ d)
    (hdk : d + max (binderDepthOf e₁) (binderDepthOf e₂) ≤ ctx.length + k)
    (ht₁ : LHasType ctx e₁ exprSortIdx) (ht₂ : LHasType ctx e₂ exprSortIdx)
    (hc : CanonEq e₁ e₂) :
    LAlphaEq (extCtx ctx k) e₁ e₂ := by
  have h1 := alphaEq_canonAt_expr (k := k) hwf hg hd (by omega) ht₁
  have h2 := alphaEq_canonAt_expr (k := k) hwf hg hd (by omega) ht₂
  have hEq : canonAt d [] e₁ = canonAt d [] e₂ :=
    hc d (varsBelow_mono hd ht₁.varsBelow) (varsBelow_mono hd ht₂.varsBelow)
  exact alphaEq_trans h1 (hEq ▸ alphaEqUnder_symm h2)

theorem alphaEq_mkHas {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {E c k A₁ A₂ : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hc : LHasType ctx c nameSortIdx)
    (hk : LHasType ctx k numSortIdx) (hαA : LAlphaEq ctx A₁ A₂) :
    LAlphaEq ctx (mkHas E c k A₁) (mkHas E c k A₂) :=
  .term td_has rfl rfl (fun p _ hp => by rcases p with _ | _ | _ | _ | p <;> simp at hp)
    (fun p s deps a₁ a₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hE
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hc
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hk
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαA
      · simp at hp)

theorem alphaEq_mkEquation {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {E k a₁ b₁ T₁ a₂ b₂ T₂ : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hk : LHasType ctx k numSortIdx)
    (hαa : LAlphaEq ctx a₁ a₂) (hαb : LAlphaEq ctx b₁ b₂) (hαT : LAlphaEq ctx T₁ T₂) :
    LAlphaEq ctx (mkEquation E k a₁ b₁ T₁) (mkEquation E k a₂ b₂ T₂) :=
  .term td_equation rfl rfl (fun p _ hp => by rcases p with _ | _ | _ | _ | _ | p <;> simp at hp)
    (fun p s deps x₁ x₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | _ | _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hE
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hk
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαa
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαb
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαT
      · simp at hp)

theorem alphaEq_mkInstExpr {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {ls a₁ b₁ a₂ b₂ : Preterm}
    (hls : LHasType ctx ls levelsSortIdx)
    (hαa : LAlphaEq ctx a₁ a₂) (hαb : LAlphaEq ctx b₁ b₂) :
    LAlphaEq ctx (mkInstExpr ls a₁ b₁) (mkInstExpr ls a₂ b₂) :=
  .term td_instExpr rfl rfl (fun p _ hp => by rcases p with _ | _ | _ | p <;> simp at hp)
    (fun p s deps x₁ x₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hls
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαa
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαb
      · simp at hp)

theorem alphaEq_mkSubst {ctx : Context} {x₁ x₂ : Nat} {a₁ b₁ r₁ a₂ b₂ r₂ : Preterm}
    (hx₁ : ctx[x₁]? = some (.bound exprSortIdx)) (hx₂ : ctx[x₂]? = some (.bound exprSortIdx))
    (hαa : LAlphaEq ctx a₁ a₂) (hαb : LAlphaEqUnder ctx [(x₁, x₂)] b₁ b₂) (hαr : LAlphaEq ctx r₁ r₂) :
    LAlphaEq ctx (mkSubst (.var x₁) a₁ b₁ r₁) (mkSubst (.var x₂) a₂ b₂ r₂) :=
  .term td_subst rfl rfl
    (fun p s hp => by
      rcases p with _ | _ | _ | _ | p <;> simp at hp
      subst hp; exact ⟨x₁, x₂, rfl, rfl, hx₁, hx₂⟩)
    (fun p s deps y₁ y₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | _ | p
      · simp at hp
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαa
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        rw [boundDeps_subst] at hext
        simp only [extractBoundPairs, List.getElem?_cons_zero, Bind.bind, Option.bind, Option.some.injEq] at hext
        subst hext; simpa using hαb
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαr
      · simp at hp)

theorem alphaEq_mkLookup {ctx : Context} {G₁ x₁ A₁ G₂ x₂ A₂ : Preterm}
    (hαG : LAlphaEq ctx G₁ G₂) (hαx : LAlphaEq ctx x₁ x₂) (hαA : LAlphaEq ctx A₁ A₂) :
    LAlphaEq ctx (mkLookup G₁ x₁ A₁) (mkLookup G₂ x₂ A₂) :=
  .term td_lookup rfl rfl (fun p _ hp => by rcases p with _ | _ | _ | p <;> simp at hp)
    (fun p s deps y₁ y₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαG
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαx
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαA
      · simp at hp)

theorem alphaEq_mkEq {ctx : Context}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx) (hg : GroundRegular ctx)
    {E n G₁ a₁ b₁ A₁ G₂ a₂ b₂ A₂ : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hαG : LAlphaEq ctx G₁ G₂) (hαa : LAlphaEq ctx a₁ a₂)
    (hαb : LAlphaEq ctx b₁ b₂) (hαA : LAlphaEq ctx A₁ A₂) :
    LAlphaEq ctx (mkEq E n G₁ a₁ b₁ A₁) (mkEq E n G₂ a₂ b₂ A₂) :=
  .term td_eq rfl rfl (fun p _ hp => by rcases p with _ | _ | _ | _ | _ | _ | p <;> simp at hp)
    (fun p s deps y₁ y₂ pairs hp ha1 ha2 hext => by
      rcases p with _ | _ | _ | _ | _ | _ | p
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hE
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using alphaEqUnder_refl_of_atomic hwf hg (by decide) hn
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαG
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαa
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαb
      · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
        obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; subst hext
        simpa [LAlphaEq, AlphaEq] using hαA
      · simp at hp)

/-- Constructive output of extracting a literal MM0 proof from a GSLT `DerivFrom` tree:
a renamed-apart literal conclusion `chosen` (alpha-equivalent to the encoded GSLT conclusion),
the number of appended `expr` dummies `numDummies`, and a checked `ProofWitness`. -/
structure ExtractedProof (ctx : Context) (hyps : List Preterm) (enc : Preterm) (m₀ : Nat) : Type where
  chosen : Preterm
  numDummies : Nat
  proof : ProofWitness
  ge_m0 : m₀ ≤ numDummies
  typed : LHasType (extCtx ctx numDummies) chosen claimSortIdx
  alphaEqEnc : LAlphaEq (extCtx ctx numDummies) enc chosen
  checks : LChecks (extCtx ctx numDummies) hyps proof chosen

/-- Dispatch a computed `ElimWitness` into a concrete checked `ExtractedProof`,
choosing a renamed-apart literal representative when required (e.g. `subst`, `instExpr`, `lookup`, `eq`). -/
def extractFromElim {ctx₀ : Context} {hyps : List Preterm} {m : Nat} {e : Preterm}
    (hwf₀ : Context.WellFormed leanAlphaTheory.sortSignature ctx₀)
    (hg₀ : GroundRegular ctx₀)
    (w : ElimWitness ctx₀ (extCtx ctx₀ m) hyps e) :
    ExtractedProof ctx₀ hyps e m :=
  let cur := extCtx ctx₀ m
  have hwf : Context.WellFormed leanAlphaTheory.sortSignature cur := extCtx_wellFormed hwf₀ m
  have hg : GroundRegular cur := extCtx_groundRegular hg₀ m
  let ⟨ht, pl⟩ := w
  match e, pl, ht with
  | e, .atomic _ cw, ht =>
      { chosen := e
        numDummies := m + cw.1
        proof := cw.2.1
        ge_m0 := Nat.le_add_right m cw.1
        typed := hasType_ctx_eq (extCtx_add ctx₀ m cw.1) (ht.weakenContext _)
        alphaEqEnc := alphaEq_ctx_eq (extCtx_add ctx₀ m cw.1)
          (alphaEq_refl_of_hasType (extCtx_groundRegular hg cw.1) (ht.weakenContext _))
        checks := lchecks_ctx_eq (extCtx_add ctx₀ m cw.1) cw.2.2.down }
  | _, @ElimPayload.has _ _ _ E c k A A₀ idx hlt hp, ht =>
      have ⟨hE, hc, hk⟩ : LHasType cur E worldSortIdx ∧ LHasType cur c nameSortIdx ∧ LHasType cur k numSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkHas, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_has] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
      { chosen := mkHas E c k A₀
        numDummies := m
        proof := .hyp idx
        ge_m0 := Nat.le_refl m
        typed := hasType_applyArgs_of_fits td_has
          (.cons (.regular hE) (.cons (.regular hc) (.cons (.regular hk) (.cons (.regular (hp.down.1.hasType.weakenContext _)) .nil))))
        alphaEqEnc := alphaEq_mkHas hwf hg hE hc hk (alphaEqUnder_symm hp.down.2.1)
        checks := .hyp (by rw [List.getElem?_eq_getElem hlt, hp.down.2.2]) }
  | _, @ElimPayload.equation _ _ _ E k a b T a₀ b₀ T₀ idx hlt hp, ht =>
      have ⟨hE, hk⟩ : LHasType cur E worldSortIdx ∧ LHasType cur k numSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkEquation, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_equation] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
      { chosen := mkEquation E k a₀ b₀ T₀
        numDummies := m
        proof := .hyp idx
        ge_m0 := Nat.le_refl m
        typed := hasType_applyArgs_of_fits td_equation
          (.cons (.regular hE) (.cons (.regular hk)
            (.cons (.regular (hp.down.1.hasType.weakenContext _))
              (.cons (.regular (hp.down.2.1.hasType.weakenContext _))
                (.cons (.regular (hp.down.2.2.1.hasType.weakenContext _)) .nil)))))
        alphaEqEnc := alphaEq_mkEquation hwf hg hE hk
          (alphaEqUnder_symm hp.down.2.2.2.1)
          (alphaEqUnder_symm hp.down.2.2.2.2.1)
          (alphaEqUnder_symm hp.down.2.2.2.2.2.1)
        checks := .hyp (by rw [List.getElem?_eq_getElem hlt, hp.down.2.2.2.2.2.2]) }
  | _, @ElimPayload.instExpr _ _ _ ls a b iw, ht =>
      have ⟨hls, ha, _⟩ : LHasType cur ls levelsSortIdx ∧ LHasType cur a exprSortIdx ∧ LHasType cur b exprSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkInstExpr, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_instExpr] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
      let kA := binderDepthOf a
      let a' := canonAt cur.length [] a
      have hwfA := extCtx_wellFormed hwf kA
      have hgA := extCtx_groundRegular hg kA
      have hαa : LAlphaEq (extCtx cur kA) a a' :=
        alphaEq_canonAt_expr hwf hg (Nat.le_refl _) (by omega) ha
      have hirA : InstReady (extCtx cur kA) a' :=
        instReady_of_canonAt_instExprW hwf iw (Nat.le_refl _)
          (fun _ h => by simp at h) (fun _ h => by simp at h) (fun _ h => by simp at h)
          ha.varsBelow (by omega)
      let iw' := (iw.weakenExt kA).alpha_left hwfA (ρ₁ := []) (ρ₂ := []) (ρ := [])
        (fun _ _ _ h1 h2 => Eq.trans h1 h2) (alphaEqUnder_symm hαa)
      let ⟨b', ⟨hprop⟩, kI, pfI, ⟨hchkI⟩⟩ := iw'.realize hwfA hgA (hls.weakenContext _) hirA
      have hwfF := extCtx_wellFormed hwfA kI
      have hgF := extCtx_groundRegular hgA kI
      have hCtxEq : extCtx (extCtx (extCtx ctx₀ m) kA) kI = extCtx ctx₀ (m + (kA + kI)) := by
        rw [extCtx_add, extCtx_add]
      { chosen := mkInstExpr ls a' b'
        numDummies := m + (kA + kI)
        proof := pfI
        ge_m0 := Nat.le_add_right m _
        typed := hasType_ctx_eq hCtxEq
          (hasType_applyArgs_of_fits td_instExpr
            (.cons (.regular ((hls.weakenContext _).weakenContext _))
              (.cons (.regular (hirA.hasType.weakenContext _)) (.cons (.regular (hprop.1.weakenContext _)) .nil))))
        alphaEqEnc := alphaEq_ctx_eq hCtxEq
          (alphaEq_mkInstExpr hwfF hgF ((hls.weakenContext _).weakenContext _)
            (extCtx_alphaEq_mono hgA (Nat.zero_le kI) (alphaEq_ctx_eq (extCtx_zero _).symm hαa))
            (extCtx_alphaEq_mono hgA (Nat.zero_le kI) (alphaEq_ctx_eq (extCtx_zero _).symm (alphaEqUnder_symm hprop.2.1))))
        checks := lchecks_ctx_eq hCtxEq hchkI }
  | _, @ElimPayload.subst _ _ _ x a b r hsr, ht =>
      have ⟨hx, ha, hb, hr⟩ :
          cur[x]? = some (.bound exprSortIdx) ∧ LHasType cur a exprSortIdx ∧
          LHasType cur b exprSortIdx ∧ LHasType cur r exprSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkSubst, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_subst] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _⟩⟩⟩⟩
          cases h0 with
          | bound hx0 =>
              exact ⟨hx0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2, fitsBinder_regular_hasType h3⟩
      let z := cur.length
      let dA := z + 1
      let dB := dA + binderDepthOf a
      let a' := canonAt dA [] a
      let b0 := canonAt dB [] b
      let b' := canonAt dB [(x, z)] b
      let r' := replaceVar z a' b'
      let k0 := 1 + binderDepthOf a + binderDepthOf b
      let dC := cur.length + k0
      let k := k0 + max (binderDepthOf r) (binderDepthOf r')
      have hxlt : x < cur.length := (List.getElem?_eq_some_iff.mp hx).1
      have hwfK := extCtx_wellFormed hwf k
      have hgK := extCtx_groundRegular hg k
      have hxK : (extCtx cur k)[x]? = some (.bound exprSortIdx) := by rw [extCtx_getElem?_lt hxlt]; exact hx
      have hzK : (extCtx cur k)[z]? = some (.bound exprSortIdx) :=
        extCtx_getElem?_ge (Nat.le_refl _) (by omega)
      have ha' : LHasType (extCtx cur k) a' exprSortIdx :=
        canonAt_hasType_expr (d := dA) (k := k) (env := []) hwf (by omega)
          (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
      have hnza' : ¬ Preterm.Occurs z a' := by
        intro hoc
        obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (Nat.lt_succ_self z) hoc
        have hlt : i < cur.length := by
          by_contra hge; exact not_occurs_of_varsBelow (by omega) ha.varsBelow hi
        simp [substEnv] at heq; omega
      have hb' : LHasType (extCtx cur k) b' exprSortIdx :=
        canonAt_hasType_expr (d := dB) (k := k) (env := [(x, z)]) hwf (by omega)
          (fun p hp => by simp at hp; subst hp; exact hx)
          (fun p hp => by simp at hp; subst hp; exact hzK)
          (by omega) hb
      have hord_b' : CanonOrdered dB b' :=
        canonAt_canonOrdered_expr hwf
          (fun p hp => by simp at hp; subst hp; exact hx)
          (fun p hp => by simp at hp; subst hp; omega)
          (varsBelow_mono (by omega) hb.varsBelow) hb
      have hvba' : Preterm.VarsBelow dB a' :=
        canonAt_varsBelow (varsBelow_mono (by omega) ha.varsBelow) (fun _ h => by simp at h)
      let rSub := synthSubstCanon (hyps := hyps) hwfK hgK hzK (by omega) ha' hvba' hnza' hb' hord_b'
      have hr' : LHasType (extCtx cur k) r' exprSortIdx :=
        replaceVar_hasType_of_canonOrdered hwfK hzK (by omega) ha' hb' hord_b'
      have hb'Eq : b' = replaceVar x (.var z) b0 :=
        (replaceVar_canonAt (d := dB) (env := []) (by omega) (fun _ h => by simp at h)).symm
      have hnzb0 : ¬ Preterm.Occurs z b0 := by
        intro hoc
        obtain ⟨i, hi, heq⟩ := occurs_canonAt_lt (show z < dB by omega) hoc
        have hlt : i < cur.length := by
          by_contra hge; exact not_occurs_of_varsBelow (by omega) hb.varsBelow hi
        simp [substEnv] at heq; omega
      have hr'Eq : r' = replaceVar x a' b0 := by
        dsimp only [r']; rw [hb'Eq]; exact replaceVar_replaceVar_fresh hnzb0
      have hcr : CanonEq r r' := by
        rw [hr'Eq]
        exact canonEq_symm (hsr dA dB (by omega)
          (varsBelow_mono (by omega) ha.varsBelow)
          (varsBelow_mono (by omega) hb.varsBelow)
          (varsBelow_mono (by omega) hr.varsBelow) (Nat.le_refl _))
      have hlpXZ : ∀ i < cur.length, lookupPair [(x, z)] i (substEnv [(x, z)] i) := by
        intro i hi
        by_cases hix : i = x
        · subst hix; simp only [substEnv, beq_self_eq_true, ↓reduceIte]; exact Or.inl ⟨rfl, rfl⟩
        · simp only [substEnv, beq_iff_eq, hix, ↓reduceIte]
          exact Or.inr ⟨hix, show i ≠ z by omega, rfl⟩
      have hαb : LAlphaEqUnder (extCtx cur k) [(x, z)] b b' :=
        alphaEqUnder_canonAt_expr hwf hg (by omega)
          (fun p hp => by simp at hp; subst hp; exact hx)
          (fun p hp => by simp at hp; subst hp; exact hzK)
          (fun p hp => by simp at hp; subst hp; omega)
          hlpXZ (by omega) hb
      have hr'k0 : LHasType (extCtx cur k0) r' exprSortIdx :=
        replaceVar_hasType_of_canonOrdered (extCtx_wellFormed hwf k0)
          (extCtx_getElem?_ge (Nat.le_refl _) (by omega)) (by omega)
          (canonAt_hasType_expr (d := dA) (k := k0) (env := []) hwf (by omega)
            (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha)
          (canonAt_hasType_expr (d := dB) (k := k0) (env := [(x, z)]) hwf (by omega)
            (fun p hp => by simp at hp; subst hp; exact hx)
            (fun p hp => by simp at hp; subst hp; exact extCtx_getElem?_ge (Nat.le_refl _) (by omega))
            (by omega) hb)
          hord_b'
      have hαr : LAlphaEq (extCtx cur k) r r' := by
        have h1 := alphaEq_canonAt_expr hwf hg (d := dC) (k := k) (by omega) (by omega) hr
        have h2' : LAlphaEq (extCtx (extCtx cur k0) (max (binderDepthOf r) (binderDepthOf r'))) r' (canonAt dC [] r') :=
          alphaEq_canonAt_expr (extCtx_wellFormed hwf k0) (extCtx_groundRegular hg k0)
            (d := dC) (k := max (binderDepthOf r) (binderDepthOf r'))
            (by rw [extCtx_length])
            (by rw [extCtx_length]; omega) hr'k0
        have h2 : LAlphaEq (extCtx cur k) r' (canonAt dC [] r') :=
          alphaEq_ctx_eq (extCtx_add cur k0 (max (binderDepthOf r) (binderDepthOf r'))) h2'
        have hvb_r' : Preterm.VarsBelow dC r' := by
          simpa [extCtx_length, dC] using hr'k0.varsBelow
        have hEqC : canonAt dC [] r = canonAt dC [] r' :=
          hcr dC (varsBelow_mono (by omega) hr.varsBelow) hvb_r'
        exact alphaEq_trans h1 (hEqC ▸ alphaEqUnder_symm h2)
      { chosen := mkSubst (.var z) a' b' r'
        numDummies := m + k
        proof := rSub.1
        ge_m0 := Nat.le_add_right m k
        typed := hasType_ctx_eq (extCtx_add ctx₀ m k)
          (hasType_applyArgs_of_fits td_subst
            (.cons (.bound hzK) (.cons (.regular ha') (.cons (.regular hb') (.cons (.regular hr') .nil)))))
        alphaEqEnc := alphaEq_ctx_eq (extCtx_add ctx₀ m k)
          (alphaEq_mkSubst hxK hzK
            (alphaEq_canonAt_expr hwf hg (by omega) (by omega) ha)
            hαb hαr)
        checks := lchecks_ctx_eq (extCtx_add ctx₀ m k) rSub.2.down }
  | _, @ElimPayload.alpha _ _ _ a b hc, ht =>
      have ⟨ha, hb⟩ : LHasType cur a exprSortIdx ∧ LHasType cur b exprSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkAlpha, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_alpha] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1⟩
      let wa := synthAlphaOfCanonEq (hyps := hyps) hwf hg ha hb hc
      { chosen := mkAlpha a b
        numDummies := m + wa.1
        proof := wa.2.1
        ge_m0 := Nat.le_add_right m wa.1
        typed := hasType_ctx_eq (extCtx_add ctx₀ m wa.1) (ht.weakenContext _)
        alphaEqEnc := alphaEq_ctx_eq (extCtx_add ctx₀ m wa.1)
          (alphaEq_refl_of_hasType (extCtx_groundRegular hg wa.1) (ht.weakenContext _))
        checks := lchecks_ctx_eq (extCtx_add ctx₀ m wa.1) wa.2.2.down }
  | _, @ElimPayload.lookup _ _ _ G x A M hM run, ht =>
      have ⟨hG, hx, hA⟩ : LHasType cur G scopeSortIdx ∧ LHasType cur x exprSortIdx ∧ LHasType cur A exprSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkLookup, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_lookup] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1, fitsBinder_regular_hasType h2⟩
      let r := run M (Nat.le_refl M)
      let k := max r.1 (M - cur.length + max (binderDepthOf G) (max (binderDepthOf x) (binderDepthOf A)))
      have hGc := canonAt_hasType_scope (d := M) (k := k) hwf hM (by omega) hG
      have hxc := canonAt_hasType_expr (d := M) (k := k) (env := []) hwf hM
        (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hx
      have hAc := canonAt_hasType_expr (d := M) (k := k) (env := []) hwf hM
        (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
      { chosen := mkLookup (canonAt M [] G) (canonAt M [] x) (canonAt M [] A)
        numDummies := m + k
        proof := r.2.1
        ge_m0 := Nat.le_add_right m k
        typed := hasType_ctx_eq (extCtx_add ctx₀ m k)
          (hasType_applyArgs_of_fits td_lookup
            (.cons (.regular hGc) (.cons (.regular hxc) (.cons (.regular hAc) .nil))))
        alphaEqEnc := alphaEq_ctx_eq (extCtx_add ctx₀ m k)
          (alphaEq_mkLookup
            (alphaEq_canonAt_scope hwf hg hM (by omega) hG)
            (alphaEq_canonAt_expr hwf hg hM (by omega) hx)
            (alphaEq_canonAt_expr hwf hg hM (by omega) hA))
        checks := lchecks_ctx_eq (extCtx_add ctx₀ m k) (extCtx_lchecks_mono (Nat.le_max_left _ _) r.2.2.down) }
  | _, @ElimPayload.eq _ _ _ E n G a b A M hM run, ht =>
      have ⟨hE, hn, hG, ha, hb, hA⟩ :
          LHasType cur E worldSortIdx ∧ LHasType cur n numSortIdx ∧ LHasType cur G scopeSortIdx ∧
          LHasType cur a exprSortIdx ∧ LHasType cur b exprSortIdx ∧ LHasType cur A exprSortIdx := by
        rcases hasType_head_args ht with ⟨_, _, h, _, _, _⟩ | ⟨_, _, _, h, hf, _, _, hs, hfa⟩
        · simp [mkEq, Preterm.applyArgs] at h
        · obtain ⟨rfl, rfl⟩ := applyArgs_term_inj h; rw [td_eq] at hf; cases hf
          simp at hs; subst hs
          rcases hfa with _ | ⟨h0, _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, _⟩⟩⟩⟩⟩⟩
          exact ⟨fitsBinder_regular_hasType h0, fitsBinder_regular_hasType h1,
            fitsBinder_regular_hasType h2, fitsBinder_regular_hasType h3,
            fitsBinder_regular_hasType h4, fitsBinder_regular_hasType h5⟩
      let r := run M (Nat.le_refl M)
      let k := max r.1 (M - cur.length + max (binderDepthOf G) (max (binderDepthOf a) (max (binderDepthOf b) (binderDepthOf A))))
      have hGc := canonAt_hasType_scope (d := M) (k := k) hwf hM (by omega) hG
      have hac := canonAt_hasType_expr (d := M) (k := k) (env := []) hwf hM
        (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) ha
      have hbc := canonAt_hasType_expr (d := M) (k := k) (env := []) hwf hM
        (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hb
      have hAc := canonAt_hasType_expr (d := M) (k := k) (env := []) hwf hM
        (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
      { chosen := mkEq E n (canonAt M [] G) (canonAt M [] a) (canonAt M [] b) (canonAt M [] A)
        numDummies := m + k
        proof := r.2.1
        ge_m0 := Nat.le_add_right m k
        typed := hasType_ctx_eq (extCtx_add ctx₀ m k)
          (hasType_applyArgs_of_fits td_eq
            (.cons (.regular (hE.weakenContext _)) (.cons (.regular (hn.weakenContext _))
              (.cons (.regular hGc) (.cons (.regular hac) (.cons (.regular hbc) (.cons (.regular hAc) .nil)))))))
        alphaEqEnc := alphaEq_ctx_eq (extCtx_add ctx₀ m k)
          (alphaEq_mkEq (extCtx_wellFormed hwf k) (extCtx_groundRegular hg k)
            (hE.weakenContext _) (hn.weakenContext _)
            (alphaEq_canonAt_scope hwf hg hM (by omega) hG)
            (alphaEq_canonAt_expr hwf hg hM (by omega) ha)
            (alphaEq_canonAt_expr hwf hg hM (by omega) hb)
            (alphaEq_canonAt_expr hwf hg hM (by omega) hA))
        checks := lchecks_ctx_eq (extCtx_add ctx₀ m k) (extCtx_lchecks_mono (Nat.le_max_left _ _) r.2.2.down) }

theorem dummyList_map_bound_eq_replicate {ds : List Nat}
    (hallow : ∀ s ∈ ds, DummyAllowedVal leanAlphaTheory s) :
    ds.map Binder.bound = List.replicate ds.length (.bound exprSortIdx) := by
  induction ds with
  | nil => rfl
  | cons s ss ih =>
      have hs : s = exprSortIdx := (leanAlpha_dummyAllowed_iff s).mp (hallow s List.mem_cons_self)
      subst hs
      simp [List.replicate_succ, ih (fun x hx => hallow x (List.mem_cons_of_mem _ hx))]

/-- **General GSLT-to-MM0 Checked Proof Extractor (`extractDerivFrom`)**:
from ANY closed `DerivFrom` tree in `withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ`
under `WorldHypReady` hypotheses, computably constructs a renamed-apart literal MM0 conclusion
`chosen` (reading to the same GSLT judgment), a dummy count `numDummies`, and a checked
`ProofWitness` verified by `LChecks` and `ProofWitness.check`. -/
def extractDerivFrom
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let enc := encodeTerm regOf varOf ctx.length t
    ExtractedProof ctx hyps enc.1 enc.2.length :=
  have hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType leanAlphaTheory.termSignature ctx h [] s :=
    fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hhypsReady h hm)⟩
  have hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hhypsReady h hm)).varsBelow
  let res := derivFromToAlphaDeriv_encoded leanAlphaTheory_tableWF leanAlphaTheory_binderSortsNonFree
    hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
    hhypsBelow hhypsTyped hhypsFA d
  have hEqCtx : ctx ++ (encodeTerm regOf varOf ctx.length t).2.map Binder.bound =
      extCtx ctx (encodeTerm regOf varOf ctx.length t).2.length := by
    rw [dummyList_map_bound_eq_replicate res.2.2.2.down.1]; rfl
  let w := elimAlphaDeriv hctxWf hground hhypsReady res.2.2.1 (encodeTerm regOf varOf ctx.length t).2.length hEqCtx
  extractFromElim hctxWf hground w

theorem extractDerivFrom_checks
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractDerivFrom hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d
    LChecks (extCtx ctx res.numDummies) hyps res.proof res.chosen :=
  (extractDerivFrom hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d).checks

theorem extractDerivFrom_check_eq_true
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractDerivFrom hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d
    ProofWitness.check leanAlphaTheory.termSignature (fun _ => none) leanAlphaTheory.theoremSignature
      (extCtx ctx res.numDummies) hyps res.proof res.chosen = true :=
  (ProofWitness.check_iff _ _ _ _ _ _ _).mpr
    (extractDerivFrom_checks hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d)

/-- The renamed-apart literal conclusion chosen by `extractDerivFrom` reads back to the
exact same native-binder GSLT term (under dummy weakening). -/
theorem extractDerivFrom_reads
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractDerivFrom hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d
    ∃ (Δ_f : Ctx (mm0Sig leanAlphaTheory)) (env_f : VarEnv (mm0Sig leanAlphaTheory) (Δ_f ++ Γ)),
      CtxReading leanAlphaTheory (extCtx ctx res.numDummies) (Δ_f ++ Γ) env_f B regMap ∧
      ReadsTerm regMap env_f res.chosen hd.val
        (rename (S := signature (mm0Sig leanAlphaTheory) B.arity) (weakenBy (S := mm0Sig leanAlphaTheory) Δ_f) t) := by
  dsimp only
  set enc := encodeTerm regOf varOf ctx.length t
  set res := extractDerivFrom hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf hhypsReady hhypsFA d
  have hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType leanAlphaTheory.termSignature ctx h [] s :=
    fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hhypsReady h hm)⟩
  have hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hhypsReady h hm)).varsBelow
  have hvarCtx : ∀ (s' : MM0Sort leanAlphaTheory) (v : Var Γ s'),
      varOf s' v < ctx.length ∧ ctx[varOf s' v]? = some (Binder.bound s'.val) := by
    intro s' v
    have hc := hcr.env_some_bound (varOf s' v) s' v (hvarOf s' v)
    exact ⟨(List.getElem?_eq_some_iff.mp hc).1, hc⟩
  have hspec := encodeTerm_spec leanAlphaTheory_binderSortsNonFree hGroundArity regOf t ctx varOf hctxWf hregOf hvarCtx
  have hdsAllow : ∀ s ∈ enc.2, DummyAllowedVal leanAlphaTheory s := hspec.1
  have hEqCtx0 : ctx ++ enc.2.map Binder.bound = extCtx ctx enc.2.length := by
    rw [dummyList_map_bound_eq_replicate hdsAllow]; rfl
  let allDummies := enc.2 ++ List.replicate (res.numDummies - enc.2.length) exprSortIdx
  have hAllAllow : ∀ s ∈ allDummies, DummyAllowedVal leanAlphaTheory s := by
    intro s hs
    rcases List.mem_append.mp hs with hs1 | hs2
    · exact hdsAllow s hs1
    · rw [(List.mem_replicate.mp hs2).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl
  let app := appendDummyData ctx.length env varOf allDummies hAllAllow
  have hApp := appendDummyData_spec allDummies hAllAllow ctx Γ env varOf hctxWf hcr hvarOf
  have hCtxEq : ctx ++ allDummies.map Binder.bound = extCtx ctx res.numDummies := by
    rw [dummyList_map_bound_eq_replicate hAllAllow]
    have hge : enc.2.length ≤ res.numDummies := res.ge_m0
    have hlen : allDummies.length = res.numDummies := by
      simp [allDummies]; omega
    rw [hlen]; rfl
  have hEncTypedF : LHasType (extCtx ctx res.numDummies) enc.1 hd.val.val := by
    have ht0 : LHasType (ctx ++ enc.2.map Binder.bound) enc.1 hd.val.val := hspec.2.1
    rw [hEqCtx0] at ht0
    exact extCtx_hasType_mono res.ge_m0 ht0
  have hhdClaim : hd.val.val = claimSortIdx :=
    leanAlpha_provable_sort_eq_claim hd.property.choose_spec.1 hd.property.choose_spec.2
  have hChosenTypedF : LHasType (extCtx ctx res.numDummies) res.chosen hd.val.val := hhdClaim.symm ▸ res.typed
  have hreadEncF : ReadsTerm regMap app.2.1 enc.1 hd.val
      (rename (S := signature (mm0Sig leanAlphaTheory) B.arity) (weakenBy (S := mm0Sig leanAlphaTheory) app.1) t) := by
    apply hspec.2.2.2 app.2.1 (weakenBy (S := mm0Sig leanAlphaTheory) app.1)
    · intro s' v
      have hlt := (hvarCtx s' v).1
      exact readsTerm_inv_bvar_var_aux (hApp.2.2.2 (.var (varOf s' v)) s' (.var v) hlt (.bvar (hvarOf s' v)))
    · intro k
      obtain ⟨hk1, hk2, _⟩ := hregOf k
      exact hApp.2.1.reg_none (regOf k) _ _ (by rw [List.getElem?_append_left hk1]; exact hk2)
  have hcrF : CtxReading leanAlphaTheory (extCtx ctx res.numDummies) (app.1 ++ Γ) app.2.1 B regMap :=
    hCtxEq ▸ hApp.2.1
  have hwfF : Context.WellFormed leanAlphaTheory.sortSignature (extCtx ctx res.numDummies) :=
    hCtxEq ▸ hApp.1
  obtain ⟨ms', t', hr1, hr2⟩ :=
    (alphaEq_iff_readTerm_eq leanAlphaTheory_tableWF hwfF hcrF hbij hEncTypedF hChosenTypedF).mp res.alphaEqEnc
  have ⟨hmsEq, htEq⟩ := hreadEncF.deterministic hr1
  cases hmsEq; cases htEq
  exact ⟨app.1, app.2.1, hcrF, hr2⟩

/-! ### Statement-level `eq` extraction (exact conclusion, zero renaming) -/

/-- **Statement-level `eq` extractor (`extractEq`)**:
given a closed `DerivFrom` tree reading to `mkEq E n mkEmpty l r A`, computably extracts a
checked `ProofWitness` for the EXACT target statement `mkEq E n mkEmpty l r A`. -/
def extractEq
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {E n l r A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hread : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    CheckedW ctx hyps (mkEq E n mkEmpty l r A) :=
  have hhypsTyped : ∀ h ∈ hyps, ∃ s, Preterm.HasType leanAlphaTheory.termSignature ctx h [] s :=
    fun h hm => ⟨claimSortIdx, derives_hasType_claim_of_worldHyp (hhypsReady h hm)⟩
  have hhypsBelow : ∀ h ∈ hyps, Preterm.VarsBelow ctx.length h :=
    fun h hm => (derives_hasType_claim_of_worldHyp (hhypsReady h hm)).varsBelow
  have hhdClaim : hd.val.val = claimSortIdx :=
    leanAlpha_provable_sort_eq_claim hd.property.choose_spec.1 hd.property.choose_spec.2
  have hconclTyped : LHasType ctx (mkEq E n mkEmpty l r A) hd.val.val := by
    rw [hhdClaim]
    exact hasType_applyArgs_of_fits td_eq
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hasType_mkEmpty)
        (.cons (.regular hl) (.cons (.regular hr) (.cons (.regular hA) .nil))))))
  let ad := derivFromToAlphaDeriv leanAlphaTheory_tableWF leanAlphaTheory_binderSortsNonFree
    hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
    hhypsBelow hhypsTyped hhypsFA hconclTyped hread d
  let w := elimAlphaDeriv hctxWf hground hhypsReady ad 0 (extCtx_zero ctx).symm
  let eq0 := w.asEq
  let r0 := eq0.2.2 eq0.1 (Nat.le_refl eq0.1)
  have hM : ctx.length ≤ eq0.1 := by simpa [extCtx_zero] using eq0.2.1.down
  have hEmptyC : canonAt eq0.1 [] mkEmpty = mkEmpty := rfl
  let k1 := max r0.1 (eq0.1 - ctx.length + max (binderDepthOf l) (max (binderDepthOf r) (binderDepthOf A)))
  have hlc := canonAt_hasType_expr (d := eq0.1) (k := k1) (env := []) hctxWf hM
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hl
  have hrc := canonAt_hasType_expr (d := eq0.1) (k := k1) (env := []) hctxWf hM
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hr
  have hAc := canonAt_hasType_expr (d := eq0.1) (k := k1) (env := []) hctxWf hM
    (fun _ h => by simp at h) (fun _ h => by simp at h) (by omega) hA
  have hr0' : LChecks (extCtx ctx k1) hyps r0.2.1
      (mkEq E n mkEmpty (canonAt eq0.1 [] l) (canonAt eq0.1 [] r) (canonAt eq0.1 [] A)) := by
    have h0 : LChecks (extCtx ctx r0.1) hyps r0.2.1
        (mkEq E n mkEmpty (canonAt eq0.1 [] l) (canonAt eq0.1 [] r) (canonAt eq0.1 [] A)) := by
      simpa [extCtx_zero, hEmptyC] using r0.2.2.down
    exact extCtx_lchecks_mono (Nat.le_max_left _ _) h0
  let w2 := eqAlignWitness (extCtx_wellFormed hctxWf k1) (extCtx_groundRegular hground k1)
    (hE.weakenContext _) (hn.weakenContext _) hasType_mkEmpty
    hlc hrc hAc (hl.weakenContext _) (hr.weakenContext _) (hA.weakenContext _)
    (canonEq_canonAt_self_expr hctxWf (varsBelow_mono hM hl.varsBelow) hl)
    (canonEq_canonAt_self_expr hctxWf (varsBelow_mono hM hr.varsBelow) hr)
    (canonEq_canonAt_self_expr hctxWf (varsBelow_mono hM hA.varsBelow) hA)
    r0.2.1 hr0'
  Sigma.mk (k1 + w2.1) (Sigma.mk w2.2.1 ⟨lchecks_ctx_eq (extCtx_add ctx k1 w2.1) w2.2.2.down⟩)

theorem extractEq_checks
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {E n l r A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hread : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractEq hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
      hhypsReady hhypsFA hE hn hl hr hA hread d
    LChecks (extCtx ctx res.1) hyps res.2.1 (mkEq E n mkEmpty l r A) :=
  (extractEq hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
    hhypsReady hhypsFA hE hn hl hr hA hread d).2.2.down

theorem extractEq_check_eq_true
    {ctx : Context} (hctxWf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hground : GroundRegular ctx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    (hbij : RegBijective leanAlphaTheory B regMap)
    (hGroundArity : ∀ k : B.Names, (B.arity k).1 = [])
    (regOf : B.Names → Nat)
    (hregOf : ∀ k : B.Names, regOf k < ctx.length ∧
      ctx[regOf k]? = some (Binder.regular (B.arity k).2.val ∅) ∧
      regMap (regOf k) = some ⟨k, []⟩)
    (varOf : ∀ s : MM0Sort leanAlphaTheory, Var Γ s → Nat)
    (hvarOf : ∀ s v, env (varOf s v) = some ⟨s, v⟩)
    {hyps : List Preterm} {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsReady : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {E n l r A : Preterm}
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hread : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractEq hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
      hhypsReady hhypsFA hE hn hl hr hA hread d
    ProofWitness.check leanAlphaTheory.termSignature (fun _ => none) leanAlphaTheory.theoremSignature
      (extCtx ctx res.1) hyps res.2.1 (mkEq E n mkEmpty l r A) = true :=
  (extractEq hctxWf hground hcr hbij hGroundArity regOf hregOf varOf hvarOf
    hhypsReady hhypsFA hE hn hl hr hA hread d).check_eq_true

/-- **Statement-level `eq` extractor under the exact hypotheses of `BinderConversion.equality_iff`**
(`hwf`, `hg`, `hhyps`, `hE`, `hn`, `hl`, `hr`, `hA`) paired with the canonical context reading
(`ctxBoundData` / `ctxRegularFrame`, supplying `regOf` / `varOf` automatically via `ctxRegOf` / `ctxVarOf`). -/
def extractEq_of_equality_iff_hyps
    {ctx : Context} {hyps : List Preterm} {E n l r A : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hbd : ctxBoundData leanAlphaTheory ctx = some ⟨Γ, env⟩)
    (hreg : ctxRegularFrame leanAlphaTheory ctx = some ⟨B, regMap⟩)
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hread : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    CheckedW ctx hyps (mkEq E n mkEmpty l r A) :=
  let hregSpec := ctxRegOf_spec hg hcr hreg
  extractEq hwf hg hcr (regBijective_of_ctxRegularFrame hreg)
    hregSpec.1 (ctxRegOf leanAlphaTheory ctx hreg) hregSpec.2
    (ctxVarOf leanAlphaTheory ctx hbd) (ctxVarOf_spec leanAlphaTheory ctx hbd)
    hhyps hhypsFA hE hn hl hr hA hread d

theorem extractEq_of_equality_iff_hyps_checks
    {ctx : Context} {hyps : List Preterm} {E n l r A : Preterm}
    (hwf : Context.WellFormed leanAlphaTheory.sortSignature ctx)
    (hg : GroundRegular ctx)
    (hhyps : ∀ h ∈ hyps, WorldHypReady ctx h)
    (hE : LHasType ctx E worldSortIdx) (hn : LHasType ctx n numSortIdx)
    (hl : LHasType ctx l exprSortIdx) (hr : LHasType ctx r exprSortIdx)
    (hA : LHasType ctx A exprSortIdx)
    {Γ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Γ}
    {B : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory B}
    (hbd : ctxBoundData leanAlphaTheory ctx = some ⟨Γ, env⟩)
    (hreg : ctxRegularFrame leanAlphaTheory ctx = some ⟨B, regMap⟩)
    (hcr : CtxReading leanAlphaTheory ctx Γ env B regMap)
    {hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B)}
    (hhypsFA : List.Forall₂
      (fun (h : Preterm) (j : Judgment (mm0JudgeArity leanAlphaTheory) B) =>
        ∃ t, j = ⟨j.head, Γ, .cons t .nil⟩ ∧ ReadsTerm regMap env h j.head.val t)
      hyps hypsJ)
    {hd : MM0Head leanAlphaTheory}
    {t : OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val}
    (hread : ReadsTerm regMap env (mkEq E n mkEmpty l r A) hd.val t)
    (d : DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) B hypsJ)
      (emptyFrame (signature (mm0Sig leanAlphaTheory) B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨hd, Γ, .cons t .nil⟩)) :
    let res := extractEq_of_equality_iff_hyps hwf hg hhyps hE hn hl hr hA hbd hreg hcr hhypsFA hread d
    LChecks (extCtx ctx res.1) hyps res.2.1 (mkEq E n mkEmpty l r A) ∧
    ProofWitness.check leanAlphaTheory.termSignature (fun _ => none) leanAlphaTheory.theoremSignature
      (extCtx ctx res.1) hyps res.2.1 (mkEq E n mkEmpty l r A) = true ∧
    GSLTQuotient.Literal leanAlphaTheory ctx hyps (mkEq E n mkEmpty l r A) := by
  dsimp only
  set res := extractEq_of_equality_iff_hyps hwf hg hhyps hE hn hl hr hA hbd hreg hcr hhypsFA hread d
  refine ⟨res.2.2.down, res.check_eq_true, ?_⟩
  have hder : LDerives (ctx ++ (List.replicate res.1 exprSortIdx).map Binder.bound) hyps
      (mkEq E n mkEmpty l r A) := by
    simpa [extCtx, List.map_replicate] using res.toDerives
  exact (GSLTQuotient.literal_iff leanAlphaTheory_tableWF hwf
    (fun h hm => (derives_hasType_claim_of_worldHyp (hhyps h hm)).varsBelow)
    (hasType_applyArgs_of_fits td_eq
      (.cons (.regular hE) (.cons (.regular hn) (.cons (.regular hasType_mkEmpty)
        (.cons (.regular hl) (.cons (.regular hr) (.cons (.regular hA) .nil))))))).varsBelow).mpr
    ⟨List.replicate res.1 exprSortIdx, fun d hd => by
      rw [(List.mem_replicate.mp hd).2]; exact (leanAlpha_dummyAllowed_iff exprSortIdx).mpr rfl, hder⟩

/-! ### Control #2 (`ctrl2`) Extractor Control: `subst` in `core.mm0 + alpha.mm0`

Constructs an explicit 1-step closed `DerivFrom` tree (`ctrl2_subst_derivFrom`) in
`withHypotheses (mm0Presentation leanAlphaTheory) ctrl2_B []` for the shared native-binder GSLT
reading of `ctrl2SubstX0` and `ctrl2SubstX1`, runs `extractDerivFrom`, and proves:
1. `ctrl2_extract_checks` & `ctrl2_extract_check_eq_true` — the extracted proof checks cleanly;
2. `ctrl2_extract_reads_ctrl2SubstX0` — the chosen conclusion reads to the exact same GSLT
   judgment as `ctrl2SubstX0` (under dummy weakening);
3. `ctrl2_extract_ne_ctrl2SubstX0` — the chosen conclusion is strictly distinct from the
   unprovable literal naming `ctrl2SubstX0` (via `ctrl2_x0_literal_unprovable`), matching
   `BinderConversion.subst_separation`.
-/

def ctrl2_levelSort : MM0Sort leanAlphaTheory := ⟨levelSortIdx, by decide⟩
def ctrl2_exprSort : MM0Sort leanAlphaTheory := ⟨exprSortIdx, by decide⟩
def ctrl2_claimSort : MM0Sort leanAlphaTheory := ⟨claimSortIdx, by decide⟩

def ctrl2_claimHead : MM0Head leanAlphaTheory :=
  ⟨ctrl2_claimSort, ⟨{ strict := true, provable := true }, by decide, rfl⟩⟩

def ctrl2_B : Frame (mm0Sig leanAlphaTheory) := emptyFrame (mm0Sig leanAlphaTheory)
def ctrl2_regMap : RegMap leanAlphaTheory ctrl2_B := fun _ => none
def ctrl2_Γ : Ctx (mm0Sig leanAlphaTheory) := [ctrl2_exprSort, ctrl2_exprSort]

def ctrl2_env : VarEnv (mm0Sig leanAlphaTheory) ctrl2_Γ
  | 0 => some ⟨ctrl2_exprSort, .zero⟩
  | 1 => some ⟨ctrl2_exprSort, .succ .zero⟩
  | _ => none

def ctrl2_varOf : ∀ s : MM0Sort leanAlphaTheory, Var ctrl2_Γ s → Nat
  | _, .zero => 0
  | _, .succ .zero => 1

theorem ctrl2_varOf_spec (s : MM0Sort leanAlphaTheory) (v : Var ctrl2_Γ s) :
    ctrl2_env (ctrl2_varOf s v) = some ⟨s, v⟩ := by
  cases v with
  | zero => rfl
  | succ v' => cases v' with | zero => rfl | succ v'' => cases v''

theorem ctrl2_ctxReading :
    CtxReading leanAlphaTheory ctrl2Ctx ctrl2_Γ ctrl2_env ctrl2_B ctrl2_regMap where
  bound_some i s hi := by
    rcases i with _ | _ | i
    · simp [ctrl2Ctx] at hi; subst hi; exact ⟨ctrl2_exprSort, .zero, rfl, rfl⟩
    · simp [ctrl2Ctx] at hi; subst hi; exact ⟨ctrl2_exprSort, .succ .zero, rfl, rfl⟩
    · simp [ctrl2Ctx] at hi
  env_some_bound i s v he := by
    rcases i with _ | _ | i
    · simp [ctrl2_env] at he; obtain ⟨rfl, _⟩ := he; rfl
    · simp [ctrl2_env] at he; obtain ⟨rfl, _⟩ := he; rfl
    · simp [ctrl2_env] at he
  reg_none i s deps hi := by
    rcases i with _ | _ | i <;> simp [ctrl2Ctx] at hi
  env_inj i j s₁ s₂ v₁ v₂ h1 h2 hs := by
    rcases i with _ | _ | i <;> rcases j with _ | _ | j <;> simp [ctrl2_env] at h1 h2
    · rfl
    · cases h1; cases h2; simp [sameVar] at hs
    · cases h1; cases h2; simp [sameVar] at hs
    · rfl
  env_surj s v := by
    cases v with
    | zero => exact ⟨0, rfl⟩
    | succ v' => cases v' with | zero => exact ⟨1, rfl⟩ | succ v'' => cases v''
  reg_some i s deps hi := by
    rcases i with _ | _ | i <;> simp [ctrl2Ctx] at hi
  reg_some_ctx i k depIdxs hr := by cases hr

theorem ctrl2_regBijective : RegBijective leanAlphaTheory ctrl2_B ctrl2_regMap where
  reg_surj k := PEmpty.elim k
  reg_inj _ _ _ _ _ hr := by cases hr

def ctrl2_opBase : MM0Op leanAlphaTheory ctrl2_levelSort :=
  ⟨baseTermIdx, ⟨[], levelSortIdx, ∅⟩, by decide, rfl, [], by decide⟩

def ctrl2_opUniv : MM0Op leanAlphaTheory ctrl2_exprSort :=
  ⟨univTermIdx, ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩, by decide, rfl,
    [([], ctrl2_levelSort)], by decide⟩

def ctrl2_opLam : MM0Op leanAlphaTheory ctrl2_exprSort :=
  ⟨lamTermIdx, ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩,
    by decide, rfl, [([], ctrl2_exprSort), ([ctrl2_exprSort], ctrl2_exprSort)], by decide⟩

def ctrl2_opSubst : MM0Op leanAlphaTheory ctrl2_claimSort :=
  ⟨substTermIdx, ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}, .regular exprSortIdx ∅],
      claimSortIdx, ∅⟩,
    by decide, rfl,
    [([], ctrl2_exprSort), ([ctrl2_exprSort], ctrl2_exprSort), ([], ctrl2_exprSort)], by decide⟩

def ctrl2_tUniv {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) ctrl2_B.arity) Γ ctrl2_exprSort :=
  .op (.inl ctrl2_opUniv) (.cons (.op (.inl ctrl2_opBase) .nil) .nil)

def ctrl2_tIdLam {Γ : Ctx (mm0Sig leanAlphaTheory)} :
    OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) ctrl2_B.arity) Γ ctrl2_exprSort :=
  .op (.inl ctrl2_opLam) (.cons ctrl2_tUniv (.cons (.var .zero) .nil))

def ctrl2_tSubst :
    OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) ctrl2_B.arity) ctrl2_Γ ctrl2_claimHead.val :=
  .op (.inl ctrl2_opSubst) (.cons ctrl2_tUniv (.cons ctrl2_tIdLam (.cons ctrl2_tIdLam .nil)))

theorem ctrl2_reads_univ {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Γ) :
    ReadsTerm ctrl2_regMap env ctrl2UnivBase ctrl2_exprSort ctrl2_tUniv :=
  ReadsTerm.term ctrl2_opUniv rfl rfl
    (ReadsArgs.cons (xs := []) (by decide)
      (ReadsTerm.term (args := []) ctrl2_opBase rfl rfl ReadsArgs.nil) ReadsArgs.nil)

theorem ctrl2_reads_idLam {Γ : Ctx (mm0Sig leanAlphaTheory)} (env : VarEnv (mm0Sig leanAlphaTheory) Γ) (y : Nat) :
    ReadsTerm ctrl2_regMap env (ctrl2IdLam y) ctrl2_exprSort ctrl2_tIdLam :=
  ReadsTerm.term ctrl2_opLam rfl rfl
    (ReadsArgs.cons (xs := []) (by rw [boundDeps_empty]; rfl) (ctrl2_reads_univ env)
      (ReadsArgs.cons (xs := [(y, ctrl2_exprSort)])
        (by
          have hbd : boundDeps ctrl2_opLam.decl.arguments {0} = [0] := by decide
          rw [hbd]; rfl)
        (ReadsTerm.bvar (show VarEnv.extend (S := mm0Sig leanAlphaTheory) [(y, ctrl2_exprSort)] env y =
          some ⟨ctrl2_exprSort, .zero⟩ by simp [VarEnv.extend, VarEnv.cons]))
        ReadsArgs.nil))

theorem ctrl2_reads_substX0 :
    ReadsTerm ctrl2_regMap ctrl2_env ctrl2SubstX0 ctrl2_claimHead.val ctrl2_tSubst :=
  ReadsTerm.term ctrl2_opSubst rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (ctrl2_reads_univ ctrl2_env)
      (ReadsArgs.cons (xs := [(0, ctrl2_exprSort)]) (by decide) (ctrl2_reads_idLam _ 0)
        (ReadsArgs.cons (xs := []) (by decide) (ctrl2_reads_idLam _ 0) ReadsArgs.nil)))

def ctrl2_substFreshAssign : BoundAssign leanAlphaTheory (axDecl substFreshAxIdx) ctrl2_Γ where
  bMap := [(0, ⟨ctrl2_exprSort, .zero⟩)]
  nodup := List.nodup_singleton 0
  onlyBound u hu := by
    cases u with
    | zero => decide
    | succ u => simp [List.lookup] at hu
  covers u hu := by
    have hu0 : u = 0 := by
      have : u ∈ [0] := hu
      simpa using this
    subst hu0
    exact ⟨ctrl2_exprSort, .zero, rfl, rfl⟩
  inj u₁ u₂ _ _ _ _ h1 h2 _ := by
    cases u₁ with
    | zero =>
        cases u₂ with
        | zero => rfl
        | succ _ => simp [List.lookup] at h2
    | succ _ => simp [List.lookup] at h1

def ctrl2_substFreshSite :
    (withHypotheses (mm0Presentation leanAlphaTheory) ctrl2_B []).Site :=
  Sum.inl (MM0Site.axiomSite substFreshAxIdx (axDecl substFreshAxIdx)
    (theoremSignature_axDecl substFreshAxIdx) ctrl2_Γ ctrl2_substFreshAssign ctrl2_claimHead (by decide))

/-- Explicit 1-step closed `DerivFrom` tree for `ctrl2`'s shared `subst` judgment in
`mm0Presentation leanAlphaTheory`. -/
def ctrl2_subst_derivFrom :
    DerivFrom (withHypotheses (mm0Presentation leanAlphaTheory) ctrl2_B [])
      (emptyFrame (signature (mm0Sig leanAlphaTheory) ctrl2_B.arity)) (fun _ => PEmpty)
      (freezeJudgment ⟨ctrl2_claimHead, ctrl2_Γ, .cons ctrl2_tSubst .nil⟩) :=
  let τ : OSLF.Binding.ContextualFamily.Assignment
      ((withHypotheses (mm0Presentation leanAlphaTheory) ctrl2_B []).rule ctrl2_substFreshSite).frame.arity
      (emptyFrame (signature (mm0Sig leanAlphaTheory) ctrl2_B.arity)).arity :=
    fun k =>
      match k with
      | ⟨0, _⟩ => freezeTerm (B := ctrl2_B) ctrl2_tUniv
      | ⟨1, _⟩ => freezeTerm (B := ctrl2_B) ctrl2_tIdLam
  have hconcl :
      (((withHypotheses (mm0Presentation leanAlphaTheory) ctrl2_B []).rule ctrl2_substFreshSite).conclusion).instantiate τ =
      freezeJudgment ⟨ctrl2_claimHead, ctrl2_Γ, .cons ctrl2_tSubst .nil⟩ := rfl
  hconcl ▸ DerivFrom.rule ctrl2_substFreshSite τ (fun p => Fin.elim0 p)

/-- Run the general constructive extractor `extractDerivFrom` on `ctrl2_subst_derivFrom`. -/
def ctrl2_extract_result :=
  extractDerivFrom ctrl2_ctx_wf ctrl2_ctx_ground ctrl2_ctxReading ctrl2_regBijective
    (fun k => PEmpty.elim k) (fun k => PEmpty.elim k) (fun k => PEmpty.elim k)
    ctrl2_varOf ctrl2_varOf_spec (hyps := []) (hypsJ := []) (fun _ h => by cases h) .nil
    ctrl2_subst_derivFrom

theorem ctrl2_extract_checks :
    LChecks (extCtx ctrl2Ctx ctrl2_extract_result.numDummies) []
      ctrl2_extract_result.proof ctrl2_extract_result.chosen :=
  ctrl2_extract_result.checks

theorem ctrl2_extract_check_eq_true :
    ProofWitness.check leanAlphaTheory.termSignature (fun _ => none) leanAlphaTheory.theoremSignature
      (extCtx ctrl2Ctx ctrl2_extract_result.numDummies) []
      ctrl2_extract_result.proof ctrl2_extract_result.chosen = true :=
  (ProofWitness.check_iff _ _ _ _ _ _ _).mpr ctrl2_extract_checks

theorem ctrl2_extract_reads_ctrl2SubstX0 :
    ∃ (Δ_f : Ctx (mm0Sig leanAlphaTheory)) (env_f : VarEnv (mm0Sig leanAlphaTheory) (Δ_f ++ ctrl2_Γ)),
      CtxReading leanAlphaTheory (extCtx ctrl2Ctx ctrl2_extract_result.numDummies) (Δ_f ++ ctrl2_Γ) env_f ctrl2_B ctrl2_regMap ∧
      ReadsTerm ctrl2_regMap env_f ctrl2_extract_result.chosen ctrl2_claimHead.val
        (rename (S := signature (mm0Sig leanAlphaTheory) ctrl2_B.arity) (weakenBy (S := mm0Sig leanAlphaTheory) Δ_f) ctrl2_tSubst) ∧
      ReadsTerm ctrl2_regMap env_f ctrl2SubstX0 ctrl2_claimHead.val
        (rename (S := signature (mm0Sig leanAlphaTheory) ctrl2_B.arity) (weakenBy (S := mm0Sig leanAlphaTheory) Δ_f) ctrl2_tSubst) := by
  obtain ⟨Δ_f, env_f, hcrF, hreadChosen⟩ :=
    extractDerivFrom_reads ctrl2_ctx_wf ctrl2_ctx_ground ctrl2_ctxReading ctrl2_regBijective
      (fun k => PEmpty.elim k) (fun k => PEmpty.elim k) (fun k => PEmpty.elim k)
      ctrl2_varOf ctrl2_varOf_spec (hyps := []) (hypsJ := []) (fun _ h => by cases h) .nil
      ctrl2_subst_derivFrom
  refine ⟨Δ_f, env_f, hcrF, hreadChosen, ?_⟩
  have hren :
      rename (S := signature (mm0Sig leanAlphaTheory) ctrl2_B.arity)
        (weakenBy (S := mm0Sig leanAlphaTheory) Δ_f) ctrl2_tSubst =
      .op (.inl ctrl2_opSubst) (.cons ctrl2_tUniv (.cons ctrl2_tIdLam (.cons ctrl2_tIdLam .nil))) := rfl
  rw [hren]
  exact ReadsTerm.term ctrl2_opSubst rfl rfl
    (ReadsArgs.cons (xs := []) (by decide) (ctrl2_reads_univ env_f)
      (ReadsArgs.cons (xs := [(0, ctrl2_exprSort)]) (by decide) (ctrl2_reads_idLam _ 0)
        (ReadsArgs.cons (xs := []) (by decide) (ctrl2_reads_idLam _ 0) ReadsArgs.nil)))

/-- The extractor's chosen literal conclusion is provably distinct from `ctrl2SubstX0`
(consistent with `BinderConversion.subst_separation`). -/
theorem ctrl2_extract_ne_ctrl2SubstX0 :
    ctrl2_extract_result.chosen ≠ ctrl2SubstX0 := by
  intro hEq
  have hder : LDerives (ctrl2Ctx ++ (List.replicate ctrl2_extract_result.numDummies exprSortIdx).map Binder.bound)
      [] ctrl2SubstX0 := by
    rw [← hEq]
    have hdef : (fun _ => none) = leanAlphaTheory.definitionSignature :=
      funext fun _ => rfl
    have hc := ctrl2_extract_checks.derives
    rw [hdef] at hc
    simpa [LDerives, extCtx, List.map_replicate] using hc
  exact ctrl2_x0_literal_unprovable (List.replicate ctrl2_extract_result.numDummies exprSortIdx) hder

#print axioms smartAlphaTrans
#print axioms check_smartAlphaTrans
#print axioms smartEqAlpha
#print axioms check_smartEqAlpha

end Mettapedia.Languages.MM0.LeanLogic.GSLTExtract
