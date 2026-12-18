module

public import Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
public import Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
public import Mettapedia.Languages.Lean.Spec.TypedDefEq

/-!
# Semantic Model of `G_LeanProj` (`core.mm0 + alpha.mm0 + proj.mm0` as GSLT) into `Spec.TypedDefEq`

Defines the Lean-side semantic interpretation of all 11 sorts and all 30 claim heads of the
byte-certified `ProjSpecTables.leanProjTheory` presentation `G_LeanProj hypsJ` into
`Mettapedia.Languages.Lean.Spec.TypedDefEq true .strictNeverZero E eqs U .safe`:

1. **Explicit `AllExpr` invariant**: `AllExpr Γ := ∀ s ∈ Γ, s = exprSort` (since `exprs` is
   `strict`, `expr` remains the unique non-strict sort of `proj.mm0`), proved closed backwards
   under every rule of `G_LeanProj hypsJ` (`g_leanProj_rule_preserves_allExpr`), yielding
   `exprG_LeanProjTheory hypsJ` with `exprG_LeanProjTheory_holds_iff`.
2. **Ground sort denotations** (`denNum`, `denWord`, `denName`, `denLevel`, `denLevels`,
   `denMask`) and **native-binder expression/spine/scope semantics** (`EvalExpr` into `Spec.Expr`
   including `.proj`, `EvalExprs` into `List Spec.Expr`, `ReadsScope` into `List Spec.LocalDecl`),
   with uniqueness, renaming, lifting, opening, and native `subst0` soundness.
3. **All 31 MM0 claim heads** (`semClaimTerm` / `semClaim`): the 20 inherited heads from
   `core.mm0 + alpha.mm0` plus all 11 new projection heads (`fstep`, `appList`, `nthExpr`,
   `appProjs`, `structInfo`, `structEtaInfo`, `walkParams`, `walkFields`, `walkFieldsG`,
   `neverZero`, `walkArgs`), together with `dummySite_sound`. The walks are literal, as the
   specification's projection rules read a declared telescope (`LitWalk`, with `WalkTrace` for
   `projDF` and `ArgTrace` for `projBeta`): each type met is literally a product. MM0 states such
   a step with a pure α premise `alpha r (pi x D B)`, and α-equivalent MM0 terms denote one
   de Bruijn `Spec.Expr`: the claim `alpha a b` reads as the equality of the two native-binder
   terms. `structInfo` and `structEtaInfo` read the records' declared types as literal telescopes.
4. **Table-generated axiom obligations (`AxiomSoundAt`)** directly against
   `ProjSpecTables.leanProjTheory.theoremSignature` (zero restated axioms) and generic
   `axiomRule?` unpacking and depth-0/1/2 freshness/opening lemmas.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics

open Lean4Lean Kernel
open Mettapedia.Languages.Lean
open Mettapedia.GSLT (InferenceTheory)
open Mettapedia.OSLF.Binding (Signature Ctx Var Args MetaArity Ren Sub
  rename renameArgs weaken weakenVar liftRen liftSub argsToSub
  rename_id rename_comp bind_id bind_rename rename_bind bind_comp sameVar sameVar_self)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Assignment generator selfArgs
  instantiate instantiateArgs instantiate_rename instantiate_generator instantiate_identity
  instantiate_comp Judgment Operator)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Hosting.Premises (ContextualInference)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.LeanLogic hiding bind Assignment Term
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.ProjSpecTables
open Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
  (SemName termSize argsSize termSize_cons1 termSize_cons2 FreeIn FreeInArgs
   freeIn_rename_iff not_freeIn_rename_of_avoid rename_congr_freeIn rename_inj_freeIn weaken_inj
   argHead0 argHead argTail argHead0_cons argHead_cons argTail_cons
   leanSemTheory leanSemTheory_holds_iff lookupVarArgs_to_ren ctxVars_var_pos allowedVarsIdx_getElem)

/-! ## Section 0: Modular Extension Interface (`ProjExtBase`, `ProjExtExpr`, `ProjExtClaims`) -/

/-- Any MM0 `Theory` extending `ProjSpecTables.leanProjTheory` on sorts `0..10`, terms `0..58`,
and axioms `0..108`, with `expr` remaining the unique non-strict sort and `claim` remaining the
unique provable sort. -/
class ProjExtBase (T : Theory) where
  sort_ext : ∀ i < 11, T.sortSignature i = leanProjTheory.sortSignature i
  term_ext : ∀ i < 59, T.termSignature i = leanProjTheory.termSignature i
  thm_ext : ∀ i < 109, T.theoremSignature i = leanProjTheory.theoremSignature i
  strict_only_expr : ∀ p ∈ T.sorts, p.2.strict = false → p.1 = exprSortIdx
  provable_only_claim : ∀ p ∈ T.sorts, p.2.provable = true → p.1 = claimSortIdx

theorem mkSort?_val {T : Theory} (s : MM0Sort T) : mkSort? T s.val = some s := by
  unfold mkSort?; simp [s.property]

theorem termArity?_regulars {T : Theory} (ss : List (MM0Sort T)) (sr : Nat) (d : Finset Nat) :
    termArity? T ⟨ss.map (fun s => .regular s.val ∅), sr, d⟩ =
      some (ss.map fun s => ([], s)) := by
  have hbd : boundDeps (ss.map fun s => Binder.regular s.val ∅) ∅ = [] :=
    List.filter_eq_nil_iff.mpr fun _ _ => by simp
  unfold termArity?
  suffices ∀ (xs : List (MM0Sort T)),
      (xs.map fun s => Binder.regular s.val ∅).foldr
        (fun b acc => match b with
          | .bound _ => acc
          | .regular s deps => do
              let bs ← positionsSorts? T (ss.map fun s => Binder.regular s.val ∅)
                (boundDeps (ss.map fun s => Binder.regular s.val ∅) deps)
              let ms ← mkSort? T s
              let rest ← acc
              pure ((bs, ms) :: rest)) (some []) =
        some (xs.map fun s => ([], s)) from this ss
  intro xs
  induction xs with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.map_cons, List.foldr_cons]
      rw [hbd, ih]
      simp [positionsSorts?, mkSort?_val]

theorem leanProjTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanProjTheory.theoremSignature id = some ax) : id < 109 := by
  have hmem : (id, ax) ∈ leanProjTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanProj_sort_profile.2.2.1 _ hmem

theorem leanProjTheory_thm_isSome (id : Fin 109) :
    (leanProjTheory.theoremSignature id.val).isSome = true :=
  List.all_eq_true.mp leanProj_sort_profile.2.2.2 id.val (List.mem_range.mpr id.isLt)

section BaseTheory
variable {T : Theory} [B : ProjExtBase T]

/-! ## Section 1: Ambient World Presentation and Explicit `AllExpr` Invariant -/

abbrev mkProjSort (s : Nat) (hs : s < 11)
    (hok : (leanProjTheory.sortSignature s).isSome = true := by decide) : MM0Sort T :=
  ⟨s, by rw [B.sort_ext s hs]; exact hok⟩

abbrev claimSort : MM0Sort T := mkProjSort claimSortIdx (by decide)
abbrev numSort : MM0Sort T := mkProjSort numSortIdx (by decide)
abbrev nameSort : MM0Sort T := mkProjSort nameSortIdx (by decide)
abbrev wordSort : MM0Sort T := mkProjSort wordSortIdx (by decide)
abbrev levelSort : MM0Sort T := mkProjSort levelSortIdx (by decide)
abbrev levelsSort : MM0Sort T := mkProjSort levelsSortIdx (by decide)
abbrev maskSort : MM0Sort T := mkProjSort maskSortIdx (by decide)
abbrev worldSort : MM0Sort T := mkProjSort worldSortIdx (by decide)
abbrev scopeSort : MM0Sort T := mkProjSort scopeSortIdx (by decide)
abbrev exprSort : MM0Sort T := mkProjSort exprSortIdx (by decide)
abbrev exprsSort : MM0Sort T := mkProjSort exprsSortIdx (by decide)

theorem ne_exprSort_of_val {s : MM0Sort T} (h : s.val ≠ exprSortIdx) : s ≠ exprSort :=
  fun heq => h (congrArg Subtype.val heq)

def claimHead : MM0Head T :=
  ⟨claimSort, ⟨{ strict := true, provable := true }, by
    change T.sortSignature claimSortIdx = some { strict := true, provable := true }
    rw [B.sort_ext claimSortIdx (by decide)]; decide, rfl⟩⟩

def B_world : Frame (mm0Sig T) :=
  ⟨Unit, fun () => ([], worldSort)⟩

abbrev S_world (T : Theory) [ProjExtBase T] : Signature :=
  signature (mm0Sig T) (B_world (T := T)).arity

abbrev FSig (T : Theory) [ProjExtBase T] : Signature :=
  { Srt := MM0Sort T
    Op := (signature (S_world T) (emptyFrame (S_world T)).arity).Op
    arity := (signature (S_world T) (emptyFrame (S_world T)).arity).arity }

theorem sameVar_fsig_eq {Γ : Ctx (FSig T)} {s₁ s₂ : MM0Sort T}
    (v₁ : Var Γ s₁) (v₂ : Var Γ s₂) :
    @sameVar (FSig T) Γ s₁ s₂ v₁ v₂ = @sameVar (mm0Sig T) Γ s₁ s₂ v₁ v₂ := by
  induction v₁ with
  | zero => cases v₂ <;> rfl
  | succ w ih => cases v₂ with | zero => rfl | succ w' => exact ih w'

abbrev G_LeanProj (hypsJ : List (Judgment (mm0JudgeArity T) B_world)) :
    Presentation (S := S_world T) (mm0JudgeArity T) :=
  withHypotheses (mm0Presentation T) B_world hypsJ

abbrev GTerm (Γ : Ctx (mm0Sig T)) (s : MM0Sort T) : Type :=
  Mettapedia.OSLF.Binding.Term (S_world T) Γ s

abbrev FTerm (Γ : Ctx (FSig T)) (s : MM0Sort T) : Type :=
  Mettapedia.OSLF.Binding.Term (FSig T) Γ s

abbrev FJudgment (T : Theory) [ProjExtBase T] : Type :=
  Judgment (S := S_world T) (mm0JudgeArity T) (emptyFrame (S_world T))

def AllExpr (Γ : Ctx (FSig T)) : Prop :=
  ∀ s ∈ Γ, s = exprSort

theorem allExpr_nil : AllExpr (T := T) [] := fun _ h => by cases h

theorem allExpr_cons {Γ : Ctx (FSig T)} (h : AllExpr Γ) :
    AllExpr (exprSort :: Γ) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · rfl
  · exact h s hs'

theorem allExpr_append {Δ Γ : Ctx (FSig T)}
    (hΔ : AllExpr Δ) (hΓ : AllExpr Γ) : AllExpr (Δ ++ Γ) := by
  intro s hs
  rcases List.mem_append.mp hs with h1 | h2
  · exact hΔ s h1
  · exact hΓ s h2

theorem allExpr_replicate (k : Nat) : AllExpr (T := T) (List.replicate k exprSort) := by
  intro s hs
  exact (List.mem_replicate.mp hs).2

theorem allExpr_var_sort {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {s : MM0Sort T} (v : Var Γ s) : s = exprSort := by
  induction v with
  | zero => exact hΓ _ List.mem_cons_self
  | succ w ih => exact ih (fun s' hs' => hΓ s' (List.mem_cons_of_mem _ hs'))

theorem no_var_of_ne_expr {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {s : MM0Sort T} (hne : s ≠ exprSort) (v : Var Γ s) : False :=
  hne (allExpr_var_sort hΓ v)

theorem dummyAllowed_eq_exprSort {s : MM0Sort T}
    (h : DummyAllowed T s) : s = exprSort := by
  obtain ⟨info, hfound, hns, _⟩ := h
  have hmem : (s.val, info) ∈ T.sorts := by
    unfold Theory.sortSignature at hfound
    exact list_lookup_mem hfound
  exact Subtype.ext (B.strict_only_expr _ hmem hns)

theorem mm0Head_eq_claimHead (h : MM0Head T) : h = claimHead := by
  obtain ⟨s, info, hfound, hprov⟩ := h
  have hmem : (s.val, info) ∈ T.sorts := by
    unfold Theory.sortSignature at hfound
    exact list_lookup_mem hfound
  exact Subtype.ext (Subtype.ext (B.provable_only_claim _ hmem hprov))

private theorem axiomRule?_contexts {T : Theory} {ax : TheoremDecl}
    {Γ : Ctx (mm0Sig T)} {bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)} {hHead : MM0Head T}
    {r : ContextualInference (mm0JudgeArity T)}
    (hok : axiomRule? T ax Γ bMap hHead = some r) :
    r.conclusion.context = Γ ∧ ∀ p ∈ r.premises, p.context = Γ := by
  obtain ⟨_, _, _, prems, rfl, _, hhyps⟩ := axiomRule?_eq_some_inv hok
  refine ⟨rfl, ?_⟩
  suffices ∀ (ps : List (Judgment (mm0JudgeArity T) _)) (hs : List Preterm),
      List.Forall₂
        (fun (pJ : Judgment (mm0JudgeArity T) _) (hyp : Preterm) =>
          ∃ tH, pJ = ⟨pJ.head, Γ, .cons tH .nil⟩ ∧ ReadsTerm _ _ hyp pJ.head.val tH)
        ps hs →
      ∀ p ∈ ps, p.context = Γ from this prems ax.hypotheses hhyps
  intro ps hs hfa
  induction hfa with
  | nil => intro p hp; cases hp
  | cons hhd _ ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | htl
      · obtain ⟨_, hpEq, _⟩ := hhd; rw [hpEq]
      · exact ih p htl

theorem g_leanProj_rule_preserves_allExpr
    (hypsJ : List (Judgment (mm0JudgeArity T) B_world))
    (site : (G_LeanProj hypsJ).Site)
    (σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanProj hypsJ).rule site).frame.arity (emptyFrame (S_world T)).arity)
    (hconcl : AllExpr (((G_LeanProj hypsJ).rule site).conclusion.instantiate σ).context) :
    ∀ p ∈ ((G_LeanProj hypsJ).rule site).premises,
      AllExpr (p.instantiate σ).context := by
  cases site with
  | inr _ => intro p hp; cases hp
  | inl msite =>
      cases msite with
      | axiomSite id ax found Γ assign hHead ok =>
          intro p hp
          have hruleEq : axiomRule? T ax Γ assign.bMap hHead =
              some ((axiomRule? T ax Γ assign.bMap hHead).get ok) :=
            (Option.some_get ok).symm
          obtain ⟨hcc, hpc⟩ := axiomRule?_contexts hruleEq
          obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hctxP : (liftRuleJudgment (B := B_world) p₀ |>.instantiate σ).context = Γ := hpc p₀ hp₀
          have hctxC : (((G_LeanProj hypsJ).rule (.inl (.axiomSite id ax found Γ assign hHead ok))).conclusion.instantiate σ).context = Γ := hcc
          rw [hctxP]; rwa [hctxC] at hconcl
      | dummySite Γ s allowed hHead =>
          intro p hp
          have hs : s = exprSort := dummyAllowed_eq_exprSort allowed
          have hpEq : p = liftRuleJudgment (B := B_world)
              ⟨hHead, s :: Γ, .cons (weaken (generator (S := mm0Sig T) (fun () => (Γ, hHead.val)) ())) .nil⟩ :=
            List.mem_singleton.mp hp
          subst hpEq
          have hctxC : (((G_LeanProj hypsJ).rule (.inl (.dummySite Γ s allowed hHead))).conclusion.instantiate σ).context = Γ := rfl
          rw [hctxC] at hconcl
          change AllExpr (s :: Γ); rw [hs]; exact allExpr_cons hconcl

def exprG_LeanProjTheory
    (hypsJ : List (Judgment (mm0JudgeArity T) B_world)) :
    InferenceTheory.{0} where
  Judgment := { j : (FJudgment T) // AllExpr j.context }
  rule concl prems :=
    ∃ (site : (G_LeanProj hypsJ).Site)
      (σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanProj hypsJ).rule site).frame.arity (emptyFrame (S_world T)).arity),
      ((G_LeanProj hypsJ).rule site).conclusion.instantiate σ = concl.val ∧
      ((G_LeanProj hypsJ).rule site).premises.map (·.instantiate σ) = prems.map Subtype.val

theorem exprG_LeanProjTheory_holds_iff
    (hypsJ : List (Judgment (mm0JudgeArity T) B_world))
    (j : (FJudgment T)) (hΓ : AllExpr j.context) :
    (exprG_LeanProjTheory hypsJ).Holds ⟨j, hΓ⟩ ↔
      (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world T)) j := by
  constructor
  · intro h
    refine InferenceTheory.Derives.rec (S := exprG_LeanProjTheory hypsJ)
      (motive := fun x _ => (G_LeanProj hypsJ).Holds (B := emptyFrame (S_world T)) x.val)
      (fun hf => False.elim hf) ?_ h
    intro x ps hr _ ih
    obtain ⟨site, σ, hconcl, hprems⟩ := hr
    rw [← hconcl]
    refine Presentation.Holds.rule site σ fun prem hmem => ?_
    have hmem' : prem.instantiate σ ∈ ps.map Subtype.val := by
      rw [← hprems]; exact List.mem_map_of_mem hmem
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hmem'
    exact hqEq ▸ ih q hq
  · intro h
    induction h with
    | rule site σ _ ih =>
        have hpremsAll := g_leanProj_rule_preserves_allExpr hypsJ site σ hΓ
        let ps : List { j : (FJudgment T) // AllExpr j.context } :=
          ((G_LeanProj hypsJ).rule site).premises.attach.map fun ⟨p, hp⟩ =>
            ⟨p.instantiate σ, hpremsAll p hp⟩
        have hpsMap : ((G_LeanProj hypsJ).rule site).premises.map (·.instantiate σ) =
            ps.map Subtype.val := by
          simp [ps, List.map_map, Function.comp_def]
        refine InferenceTheory.Derives.infer (ps := ps) ⟨site, σ, rfl, hpsMap⟩ ?_
        intro q hq
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
        exact ih p hp (hpremsAll p hp)

/-! ## Section 2: Total Ground Denotations -/

def denNum {Γ : Ctx (FSig T)} : FTerm Γ numSort → Nat
  | .var _ => 0
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 0 => 0
      | 1 =>
          if h : op.arity = [([], numSort)] then
            match _hargs : h ▸ args' with
            | .cons a .nil => denNum a + 1
          else 0
      | _ => 0
  | .op (.inl (.inr _)) _ => 0
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by exact termSize_cons1 h args _hargs

def denWord {Γ : Ctx (FSig T)} : FTerm Γ wordSort → Nat
  | .var _ => 0
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 2 => 0
      | 3 =>
          if h : op.arity = [([], wordSort)] then
            match _hargs : h ▸ args' with
            | .cons w .nil => 2 * denWord w
          else 0
      | 4 =>
          if h : op.arity = [([], wordSort)] then
            match _hargs : h ▸ args' with
            | .cons w .nil => 2 * denWord w + 1
          else 0
      | _ => 0
  | .op (.inl (.inr _)) _ => 0
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by all_goals exact termSize_cons1 h args _hargs

def denName {Γ : Ctx (FSig T)} : FTerm Γ nameSort → SemName
  | .var _ => .anon
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 5 => .anon
      | 6 =>
          if h : op.arity = [([], nameSort), ([], wordSort)] then
            match _hargs : h ▸ args' with
            | .cons p (.cons w .nil) => .str (denName p) (denWord w)
          else .anon
      | 7 =>
          if h : op.arity = [([], nameSort), ([], wordSort)] then
            match _hargs : h ▸ args' with
            | .cons p (.cons w .nil) => .num (denName p) (denWord w)
          else .anon
      | _ => .anon
  | .op (.inl (.inr _)) _ => .anon
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by all_goals exact (termSize_cons2 h args _hargs).1

def denLevel {Γ : Ctx (FSig T)} : FTerm Γ levelSort → VLevel
  | .var _ => .zero
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 8 => .zero
      | 9 =>
          if h : op.arity = [([], numSort)] then
            match _hargs : h ▸ args' with
            | .cons i .nil => .param (denNum i)
          else .zero
      | 10 =>
          if h : op.arity = [([], levelSort)] then
            match _hargs : h ▸ args' with
            | .cons a .nil => .succ (denLevel a)
          else .zero
      | 11 =>
          if h : op.arity = [([], levelSort), ([], levelSort)] then
            match _hargs : h ▸ args' with
            | .cons a (.cons b .nil) => .max (denLevel a) (denLevel b)
          else .zero
      | 12 =>
          if h : op.arity = [([], levelSort), ([], levelSort)] then
            match _hargs : h ▸ args' with
            | .cons a (.cons b .nil) => .imax (denLevel a) (denLevel b)
          else .zero
      | _ => .zero
  | .op (.inl (.inr _)) _ => .zero
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by
  · exact termSize_cons1 h args _hargs
  · exact (termSize_cons2 h args _hargs).1
  · exact (termSize_cons2 h args _hargs).2
  · exact (termSize_cons2 h args _hargs).1
  · exact (termSize_cons2 h args _hargs).2

def denLevels {Γ : Ctx (FSig T)} : FTerm Γ levelsSort → List VLevel
  | .var _ => []
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 13 => []
      | 14 =>
          if h : op.arity = [([], levelSort), ([], levelsSort)] then
            match _hargs : h ▸ args' with
            | .cons a (.cons xs .nil) => denLevel a :: denLevels xs
          else []
      | _ => []
  | .op (.inl (.inr _)) _ => []
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by exact (termSize_cons2 h args _hargs).2

def denMask {Γ : Ctx (FSig T)} : FTerm Γ maskSort → List Bool
  | .var _ => []
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 22 => []
      | 23 =>
          if h : op.arity = [([], maskSort)] then
            match _hargs : h ▸ args' with
            | .cons m .nil => false :: denMask m
          else []
      | 24 =>
          if h : op.arity = [([], maskSort)] then
            match _hargs : h ▸ args' with
            | .cons m .nil => true :: denMask m
          else []
      | _ => []
  | .op (.inl (.inr _)) _ => []
  | .op (.inr p) _ => PEmpty.elim p.key
termination_by t => termSize t
decreasing_by all_goals exact termSize_cons1 h args _hargs

theorem denNum_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ numSort) : denNum (OSLF.Binding.bind (S := FSig T) σ t) = denNum t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denNum.eq_def, denNum.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denNum.eq_def]
              conv_rhs => rw [denNum.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], numSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg (· + 1) (denNum_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by rw [_ht]; simp only [termSize, argsSize]; omega

theorem denWord_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ wordSort) : denWord (OSLF.Binding.bind (S := FSig T) σ t) = denWord t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denWord.eq_def, denWord.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denWord.eq_def]
              conv_rhs => rw [denWord.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], wordSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons w .nil => exact congrArg (2 * ·) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], wordSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons w .nil => exact congrArg (fun x => 2 * x + 1) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denName_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ nameSort) : denName (OSLF.Binding.bind (S := FSig T) σ t) = denName t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denName.eq_def, denName.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denName.eq_def]
              conv_rhs => rw [denName.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], nameSort), ([], wordSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons p (.cons w .nil) =>
                      exact congrArg₂ SemName.str (denName_bind hΓ σ p) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], nameSort), ([], wordSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons p (.cons w .nil) =>
                      exact congrArg₂ SemName.num (denName_bind hΓ σ p) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denLevel_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ levelSort) : denLevel (OSLF.Binding.bind (S := FSig T) σ t) = denLevel t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denLevel.eq_def, denLevel.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denLevel.eq_def]
              conv_rhs => rw [denLevel.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], numSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons i .nil => exact congrArg VLevel.param (denNum_bind hΓ σ i)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg VLevel.succ (denLevel_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons b .nil) =>
                      exact congrArg₂ VLevel.max (denLevel_bind hΓ σ a) (denLevel_bind hΓ σ b)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons b .nil) =>
                      exact congrArg₂ VLevel.imax (denLevel_bind hΓ σ a) (denLevel_bind hΓ σ b)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denLevels_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ levelsSort) : denLevels (OSLF.Binding.bind (S := FSig T) σ t) = denLevels t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denLevels.eq_def, denLevels.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denLevels.eq_def]
              conv_rhs => rw [denLevels.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], levelSort), ([], levelsSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons xs .nil) =>
                      exact congrArg₂ List.cons (denLevel_bind hΓ σ a) (denLevels_bind hΓ σ xs)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by rw [_ht]; simp only [termSize, argsSize]; omega

theorem denMask_bind {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    (σ : Sub (FSig T) Γ Δ) (t : FTerm Γ maskSort) : denMask (OSLF.Binding.bind (S := FSig T) σ t) = denMask t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => rw [OSLF.Binding.bind, denMask.eq_def, denMask.eq_def]
          | inl op =>
              rw [OSLF.Binding.bind, denMask.eq_def]
              conv_rhs => rw [denMask.eq_def]
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], maskSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons m .nil => exact congrArg (List.cons false) (denMask_bind hΓ σ m)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], maskSort)]
                · subst h; simp only [↓reduceDIte]
                  match args with
                  | .cons m .nil => exact congrArg (List.cons true) (denMask_bind hΓ σ m)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denNum_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ numSort) :
    denNum (rename (S := FSig T) r t) = denNum t := by rw [← bind_of_ren (S := FSig T)]; exact denNum_bind hΓ _ t
theorem denWord_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ wordSort) :
    denWord (rename (S := FSig T) r t) = denWord t := by rw [← bind_of_ren (S := FSig T)]; exact denWord_bind hΓ _ t
theorem denName_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ nameSort) :
    denName (rename (S := FSig T) r t) = denName t := by rw [← bind_of_ren (S := FSig T)]; exact denName_bind hΓ _ t
theorem denLevel_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ levelSort) :
    denLevel (rename (S := FSig T) r t) = denLevel t := by rw [← bind_of_ren (S := FSig T)]; exact denLevel_bind hΓ _ t
theorem denLevels_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ levelsSort) :
    denLevels (rename (S := FSig T) r t) = denLevels t := by rw [← bind_of_ren (S := FSig T)]; exact denLevels_bind hΓ _ t
theorem denMask_rename {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ) (r : Ren (FSig T) Γ Δ) (t : FTerm Γ maskSort) :
    denMask (rename (S := FSig T) r t) = denMask t := by rw [← bind_of_ren (S := FSig T)]; exact denMask_bind hΓ _ t

/-! ## Section 3: Canonical `scope`/`expr`/`exprs` Operators, `openAt`, and `subst0` -/

theorem termSig_proj {tid : Nat} {td : TermDecl} (hlt : tid < 59 := by decide)
    (h : leanProjTheory.termSignature tid = some td := by (try dsimp [mkProjSort]); decide +kernel) :
    T.termSignature tid = some td :=
  (B.term_ext tid hlt).trans h

def mkMM0Op (tid : Nat) (s : MM0Sort T) (td : TermDecl)
    (hfound : T.termSignature tid = some td)
    (ar : List (List (MM0Sort T) × MM0Sort T))
    (hret : td.resultSort = s.val)
    (har : termArity? T td = some ar) :
    MM0Op T s :=
  ⟨tid, td, hfound, hret, ar, har⟩

theorem termArity?_binderExpr :
    termArity? T ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩ =
      some [([], exprSort), ([exprSort], exprSort)] := by
  unfold termArity?
  simp only [List.foldr_cons, List.foldr_nil]
  have hb0 : boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}] ∅ = [] := by
    unfold boundDeps; decide
  have hb1 : boundDeps [.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}] {0} = [0] := by
    unfold boundDeps; decide
  rw [hb0, hb1]
  have hmk : mkSort? T exprSortIdx = some exprSort := mkSort?_val (T := T) exprSort
  simp only [positionsSorts?, List.mapM_nil, List.mapM_cons, List.getElem?_cons_zero,
    Binder.sort, hmk, Bind.bind, Option.bind, Pure.pure]

def opEmpty : MM0Op T scopeSort :=
  mkMM0Op 15 scopeSort ⟨[], scopeSortIdx, ∅⟩ (termSig_proj (tid := 15)) [] rfl
    (termArity?_regulars (T := T) [] _ _)
def opPush : MM0Op T scopeSort :=
  mkMM0Op 16 scopeSort ⟨[.regular scopeSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅], scopeSortIdx, ∅⟩
    (termSig_proj (tid := 16)) [([], scopeSort), ([], exprSort), ([], exprSort)] rfl
    (termArity?_regulars (T := T) [scopeSort, exprSort, exprSort] _ _)
def opUniv : MM0Op T exprSort :=
  mkMM0Op 17 exprSort ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩
    (termSig_proj (tid := 17)) [([], levelSort)] rfl
    (termArity?_regulars (T := T) [levelSort] _ _)
def opConst : MM0Op T exprSort :=
  mkMM0Op 18 exprSort ⟨[.regular nameSortIdx ∅, .regular levelsSortIdx ∅], exprSortIdx, ∅⟩
    (termSig_proj (tid := 18)) [([], nameSort), ([], levelsSort)] rfl
    (termArity?_regulars (T := T) [nameSort, levelsSort] _ _)
def opApp : MM0Op T exprSort :=
  mkMM0Op 19 exprSort ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩
    (termSig_proj (tid := 19)) [([], exprSort), ([], exprSort)] rfl
    (termArity?_regulars (T := T) [exprSort, exprSort] _ _)
def opLam : MM0Op T exprSort :=
  mkMM0Op 20 exprSort ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩
    (termSig_proj (tid := 20)) [([], exprSort), ([exprSort], exprSort)] rfl
    termArity?_binderExpr
def opPi : MM0Op T exprSort :=
  mkMM0Op 21 exprSort ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0}], exprSortIdx, ∅⟩
    (termSig_proj (tid := 21)) [([], exprSort), ([exprSort], exprSort)] rfl
    termArity?_binderExpr
def opProj : MM0Op T exprSort :=
  mkMM0Op 45 exprSort ⟨[.regular nameSortIdx ∅, .regular numSortIdx ∅, .regular exprSortIdx ∅], exprSortIdx, ∅⟩
    (termSig_proj (tid := 45)) [([], nameSort), ([], numSort), ([], exprSort)] rfl
    (termArity?_regulars (T := T) [nameSort, numSort, exprSort] _ _)
def opEnil : MM0Op T exprsSort :=
  mkMM0Op 47 exprsSort ⟨[], exprsSortIdx, ∅⟩
    (termSig_proj (tid := 47)) [] rfl
    (termArity?_regulars (T := T) [] _ _)
def opEcons : MM0Op T exprsSort :=
  mkMM0Op 48 exprsSort ⟨[.regular exprSortIdx ∅, .regular exprsSortIdx ∅], exprsSortIdx, ∅⟩
    (termSig_proj (tid := 48)) [([], exprSort), ([], exprsSort)] rfl
    (termArity?_regulars (T := T) [exprSort, exprsSort] _ _)

def mkFEmpty {Γ : Ctx (FSig T)} : FTerm Γ scopeSort := .op (.inl (.inl opEmpty)) .nil
def mkFPush {Γ : Ctx (FSig T)} (G : FTerm Γ scopeSort) (x A : FTerm Γ exprSort) : FTerm Γ scopeSort :=
  .op (.inl (.inl opPush)) (.cons G (.cons x (.cons A .nil)))
def mkFUniv {Γ : Ctx (FSig T)} (l : FTerm Γ levelSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opUniv)) (.cons l .nil)
def mkFConst {Γ : Ctx (FSig T)} (c : FTerm Γ nameSort) (ls : FTerm Γ levelsSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opConst)) (.cons c (.cons ls .nil))
def mkFApp {Γ : Ctx (FSig T)} (f a : FTerm Γ exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opApp)) (.cons f (.cons a .nil))
def mkFLam {Γ : Ctx (FSig T)} (A : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opLam)) (.cons A (.cons b .nil))
def mkFPi {Γ : Ctx (FSig T)} (A : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opPi)) (.cons A (.cons b .nil))
def mkFProj {Γ : Ctx (FSig T)} (tn : FTerm Γ nameSort) (i : FTerm Γ numSort) (s : FTerm Γ exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opProj)) (.cons tn (.cons i (.cons s .nil)))
def mkFEnil {Γ : Ctx (FSig T)} : FTerm Γ exprsSort := .op (.inl (.inl opEnil)) .nil
def mkFEcons {Γ : Ctx (FSig T)} (a : FTerm Γ exprSort) (as : FTerm Γ exprsSort) : FTerm Γ exprsSort :=
  .op (.inl (.inl opEcons)) (.cons a (.cons as .nil))

def openAt {Γ : Ctx (FSig T)} (x : Var Γ exprSort) : Ren (FSig T) (exprSort :: Γ) Γ
  | _, .zero => x
  | _, .succ v => v

def openAtInner {Γ : Ctx (FSig T)} (y : Var Γ exprSort) : Ren (FSig T) (exprSort :: exprSort :: Γ) (exprSort :: Γ)
  | _, .zero => .succ y
  | _, .succ v =>
      match v with
      | .zero => .zero
      | .succ w => .succ w

theorem rename_openAt_inj {Γ : Ctx (FSig T)} {s : MM0Sort T}
    {x : Var Γ exprSort} {t₁ t₂ : FTerm (exprSort :: Γ) s}
    (hno₁ : ¬ FreeIn (S := FSig T) (.succ x) t₁) (hno₂ : ¬ FreeIn (S := FSig T) (.succ x) t₂)
    (heq : rename (S := FSig T) (openAt x) t₁ = rename (S := FSig T) (openAt x) t₂) : t₁ = t₂ := by
  refine rename_inj_freeIn (S := FSig T) (fun s' v₁ v₂ hv₁ hv₂ hr => ?_) heq
  cases v₁ with
  | zero =>
      cases v₂ with
      | zero => rfl
      | succ w₂ => change x = w₂ at hr; subst hr; exact False.elim (hno₂ hv₂)
  | succ w₁ =>
      cases v₂ with
      | zero => change w₁ = x at hr; subst hr; exact False.elim (hno₁ hv₁)
      | succ w₂ => change w₁ = w₂ at hr; exact congrArg Var.succ hr

def sub0 {Γ : Ctx (FSig T)} (a : FTerm Γ exprSort) : Sub (FSig T) (exprSort :: Γ) Γ
  | _, .zero => a
  | _, .succ w => .var w

def subst0 {Γ : Ctx (FSig T)} {s : MM0Sort T}
    (a : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) s) : FTerm Γ s :=
  OSLF.Binding.bind (S := FSig T) (sub0 a) b

theorem subst0_var_zero {Γ : Ctx (FSig T)} (a : FTerm Γ exprSort) : subst0 a (.var .zero) = a := rfl

theorem subst0_weaken {Γ : Ctx (FSig T)} {s : MM0Sort T}
    (a : FTerm Γ exprSort) (b : FTerm Γ s) :
    subst0 a (weaken (t := exprSort) b) = b := by
  unfold subst0 weaken; rw [bind_rename (S := FSig T)]; exact bind_id (S := FSig T) b

theorem subst0_app {Γ : Ctx (FSig T)} (a : FTerm Γ exprSort) (f t : FTerm (exprSort :: Γ) exprSort) :
    subst0 a (mkFApp f t) = mkFApp (subst0 a f) (subst0 a t) := rfl

theorem subst0_proj {Γ : Ctx (FSig T)} (a : FTerm Γ exprSort)
    (tn : FTerm Γ nameSort) (i : FTerm Γ numSort) (s : FTerm (exprSort :: Γ) exprSort) :
    subst0 a (mkFProj (weaken (t := exprSort) tn) (weaken (t := exprSort) i) s) =
      mkFProj tn i (subst0 a s) := by
  change mkFProj (subst0 a (weaken (t := exprSort) tn)) (subst0 a (weaken (t := exprSort) i)) (subst0 a s) = _
  rw [subst0_weaken, subst0_weaken]

theorem subst0_var_eq_openAt {Γ : Ctx (FSig T)} {s : MM0Sort T}
    (y : Var Γ exprSort) (b : FTerm (exprSort :: Γ) s) :
    subst0 (.var y) b = rename (S := FSig T) (openAt y) b := by
  unfold subst0
  have hsub : sub0 (.var y) = fun s' v => Mettapedia.OSLF.Binding.Term.var (S := FSig T) (openAt y s' v) := by
    funext s' v; cases v <;> rfl
  rw [hsub]; exact bind_of_ren (S := FSig T) (openAt y) b

theorem weaken_subst0 {Γ : Ctx (FSig T)} {s : MM0Sort T}
    (a : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) s) :
    weaken (t := exprSort) (subst0 a b) =
      subst0 (weaken (t := exprSort) a)
        (rename (S := FSig T) (liftRen (fun _ v => .succ v) [exprSort]) b) := by
  unfold subst0 weaken
  rw [rename_bind (S := FSig T), bind_rename (S := FSig T)]
  congr 1; funext s' v; cases v <;> rfl

/-! ## Section 4: Native-Binder `EvalExpr`, `EvalExprs`, and `ReadsScope` into `Spec.Expr` -/

/-- Extra closed expression constructors (term ID `≥ 59`, no binders) extending `EvalExpr`. -/
class ProjExtExpr (T : Theory) [ProjExtBase T] where
  evalExtra : ∀ {Γ : Ctx (FSig T)}, (op : MM0Op T exprSort) → Args (FSig T) op.arity Γ → Spec.Expr → Prop
  extra_id_ge : ∀ {Γ op args e}, evalExtra (Γ := Γ) op args e → 59 ≤ op.id
  extra_unique : ∀ {Γ op args e₁ e₂},
    evalExtra (Γ := Γ) op args e₁ → evalExtra op args e₂ → e₁ = e₂
  extra_rename : ∀ {Γ Δ : Ctx (FSig T)} (_ : AllExpr Γ) (r : Ren (FSig T) Γ Δ)
    {op : MM0Op T exprSort} {args : Args (FSig T) op.arity Γ} {e : Spec.Expr},
    evalExtra op args e → evalExtra op (renameArgs (S := FSig T) r args) e
  extra_of_rename : ∀ {Γ Δ : Ctx (FSig T)} (_ : AllExpr Γ) (r : Ren (FSig T) Γ Δ)
    {op : MM0Op T exprSort} {args : Args (FSig T) op.arity Γ} {e : Spec.Expr},
    evalExtra op (renameArgs (S := FSig T) r args) e → evalExtra op args e
  extra_bind : ∀ {Γ Δ : Ctx (FSig T)} (_ : AllExpr Γ) (σ : Sub (FSig T) Γ Δ)
    {op : MM0Op T exprSort} {args : Args (FSig T) op.arity Γ} {e : Spec.Expr},
    evalExtra op args e → evalExtra op (OSLF.Binding.bindArgs (S := FSig T) σ args) e
  extra_liftN : ∀ {Γ op args e} (k : Nat), evalExtra (Γ := Γ) op args e → e.liftN 1 k = e
  extra_inst : ∀ {Γ op args e} (ea : Spec.Expr) (k : Nat), evalExtra (Γ := Γ) op args e → e.inst ea k = e
  extra_no_loose : ∀ {Γ op args e} (k : Nat), evalExtra (Γ := Γ) op args e → e.hasLooseBVar k = false

abbrev GScope (Γ : Ctx (FSig T)) : Type := Var Γ exprSort → Option Nat

def pushGScope {Γ : Ctx (FSig T)} (ρ : GScope Γ) : GScope (exprSort :: Γ)
  | .zero => some 0
  | .succ v => (ρ v).map Nat.succ

def pushVar {Γ : Ctx (FSig T)} (x : Var Γ exprSort) (ρ : GScope Γ) : GScope Γ :=
  fun v => if sameVar v x then some 0 else (ρ v).map Nat.succ

def dropZeroGScope {Γ : Ctx (FSig T)} (ρ : GScope Γ) : GScope (exprSort :: Γ)
  | .zero => none
  | .succ v => ρ v

section ExprSemantics
variable [X : ProjExtExpr T]

/-- Declarative de Bruijn reading of an `FTerm Γ exprSort` into `Spec.Expr` (with `.proj` and
any `ProjExtExpr` closed constructors). -/
inductive EvalExpr : {Γ : Ctx (FSig T)} → GScope Γ → FTerm Γ exprSort → Spec.Expr → Prop where
  | var {Γ} {ρ : GScope Γ} {v : Var Γ exprSort} {i : Nat} :
      ρ v = some i → EvalExpr ρ (.var v) (.bvar i)
  | univ {Γ} {ρ : GScope Γ} {l : FTerm Γ levelSort} :
      EvalExpr ρ (mkFUniv l) (.sort (denLevel l))
  | constant {Γ} {ρ : GScope Γ} {c : FTerm Γ nameSort} {ls : FTerm Γ levelsSort} {nm : Lean.Name} :
      denName c = SemName.embed nm →
      EvalExpr ρ (mkFConst c ls) (.const nm (denLevels ls))
  | app {Γ} {ρ : GScope Γ} {f a : FTerm Γ exprSort} {ef ea : Spec.Expr} :
      EvalExpr ρ f ef → EvalExpr ρ a ea →
      EvalExpr ρ (mkFApp f a) (.app ef ea)
  | lam {Γ} {ρ : GScope Γ} {A : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort}
      {eA eb : Spec.Expr} :
      EvalExpr ρ A eA → EvalExpr (pushGScope ρ) b eb →
      EvalExpr ρ (mkFLam A b) (.lam eA eb)
  | pi {Γ} {ρ : GScope Γ} {A : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort}
      {eA eb : Spec.Expr} :
      EvalExpr ρ A eA → EvalExpr (pushGScope ρ) b eb →
      EvalExpr ρ (mkFPi A b) (.forallE eA eb)
  | proj {Γ} {ρ : GScope Γ} {tn : FTerm Γ nameSort} {i : FTerm Γ numSort}
      {s : FTerm Γ exprSort} {nm : Lean.Name} {es : Spec.Expr} :
      denName tn = SemName.embed nm → EvalExpr ρ s es →
      EvalExpr ρ (mkFProj tn i s) (.proj nm (denNum i) es)
  | extra {Γ} {ρ : GScope Γ} {op : MM0Op T exprSort}
      {args : Args (FSig T) op.arity Γ} {e : Spec.Expr} :
      ProjExtExpr.evalExtra op args e →
      EvalExpr ρ (.op (.inl (.inl op)) args) e

/-- Reading of an `FTerm Γ exprsSort` spine into `List Spec.Expr`. -/
inductive EvalExprs : {Γ : Ctx (FSig T)} → GScope Γ → FTerm Γ exprsSort → List Spec.Expr → Prop where
  | nil {Γ} {ρ : GScope Γ} : EvalExprs ρ mkFEnil []
  | cons {Γ} {ρ : GScope Γ} {a : FTerm Γ exprSort} {as : FTerm Γ exprsSort}
      {ea : Spec.Expr} {eas : List Spec.Expr} :
      EvalExpr ρ a ea → EvalExprs ρ as eas → EvalExprs ρ (mkFEcons a as) (ea :: eas)

theorem EvalExpr.unique {Γ : Ctx (FSig T)} {ρ : GScope Γ} {t : FTerm Γ exprSort} {e₁ e₂ : Spec.Expr}
    (h₁ : EvalExpr ρ t e₁) (h₂ : EvalExpr ρ t e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | var hv => cases h₂ with | var hv' => exact congrArg Spec.Expr.bvar (Option.some.inj (hv.symm.trans hv'))
  | univ =>
      cases h₂ with
      | univ => rfl
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opUniv, mkMM0Op] at h; omega
  | constant hnm =>
      cases h₂ with
      | constant hnm' =>
          exact congrArg (fun n => Spec.Expr.const n _) (SemName.embed_injective (hnm.symm.trans hnm'))
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opConst, mkMM0Op] at h; omega
  | app _ _ ihf iha =>
      cases h₂ with
      | app hf ha => exact congrArg₂ Spec.Expr.app (ihf hf) (iha ha)
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opApp, mkMM0Op] at h; omega
  | lam _ _ ihA ihb =>
      cases h₂ with
      | lam hA hb => exact congrArg₂ Spec.Expr.lam (ihA hA) (ihb hb)
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opLam, mkMM0Op] at h; omega
  | pi _ _ ihA ihb =>
      cases h₂ with
      | pi hA hb => exact congrArg₂ Spec.Expr.forallE (ihA hA) (ihb hb)
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opPi, mkMM0Op] at h; omega
  | proj hnm _ ihs =>
      cases h₂ with
      | proj hnm' hs =>
          exact congrArg₂ (fun n e => Spec.Expr.proj n _ e)
            (SemName.embed_injective (hnm.symm.trans hnm')) (ihs hs)
      | extra hex => have h := ProjExtExpr.extra_id_ge hex; simp only [opProj, mkMM0Op] at h; omega
  | extra hex =>
      cases h₂ with
      | extra hex' => exact ProjExtExpr.extra_unique hex hex'
      | univ | constant _ | app _ _ | lam _ _ | pi _ _ | proj _ _ =>
          have h := ProjExtExpr.extra_id_ge hex
          simp only [opUniv, opConst, opApp, opLam, opPi, opProj, mkMM0Op] at h; omega

theorem EvalExprs.unique {Γ : Ctx (FSig T)} {ρ : GScope Γ} {ts : FTerm Γ exprsSort}
    {es₁ es₂ : List Spec.Expr} (h₁ : EvalExprs ρ ts es₁) (h₂ : EvalExprs ρ ts es₂) : es₁ = es₂ := by
  induction h₁ generalizing es₂ with
  | nil => cases h₂ with | nil => rfl
  | cons ha _ ih =>
      cases h₂ with
      | cons ha' htl' => exact congrArg₂ List.cons (EvalExpr.unique ha ha') (ih htl')

theorem EvalExpr.rename_scope {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {r : Ren (FSig T) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ₁ t e)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig T) v t → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExpr ρ₂ (rename (S := FSig T) r t) e := by
  induction h generalizing Δ with
  | var hv => exact .var ((hscope _ (sameVar_self _)).symm.trans hv)
  | @univ Γ ρ l =>
      change EvalExpr ρ₂ (mkFUniv (rename (S := FSig T) r l)) (.sort (denLevel l))
      rw [← denLevel_rename hΓ r l]; exact .univ
  | @constant Γ ρ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (rename (S := FSig T) r c) (rename (S := FSig T) r ls)) (.const nm (denLevels ls))
      rw [← denLevels_rename hΓ r ls]; exact .constant ((denName_rename hΓ r c).trans hnm)
  | app _ _ ihf iha =>
      exact .app (ihf hΓ (fun v hv => hscope v (Or.inl hv))) (iha hΓ (fun v hv => hscope v (Or.inr (Or.inl hv))))
  | @lam Γ' ρ' A b eA eb _ _ ihA ihb =>
      refine .lam (ihA hΓ (fun v hv => hscope v (Or.inl hv)))
        (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) fun v hv => ?_)
      cases v with
      | zero => rfl
      | succ w =>
          change (ρ' w).map Nat.succ = (ρ₂ (r exprSort w)).map Nat.succ
          rw [hscope w (Or.inr (Or.inl hv))]
  | @pi Γ' ρ' A b eA eb _ _ ihA ihb =>
      refine .pi (ihA hΓ (fun v hv => hscope v (Or.inl hv)))
        (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) fun v hv => ?_)
      cases v with
      | zero => rfl
      | succ w =>
          change (ρ' w).map Nat.succ = (ρ₂ (r exprSort w)).map Nat.succ
          rw [hscope w (Or.inr (Or.inl hv))]
  | @proj Γ' ρ' tn i s nm es hnm _ ihs =>
      change EvalExpr ρ₂ (mkFProj (rename (S := FSig T) r tn) (rename (S := FSig T) r i) (rename (S := FSig T) r s))
        (.proj nm (denNum i) es)
      rw [← denNum_rename hΓ r i]
      exact .proj ((denName_rename hΓ r tn).trans hnm) (ihs hΓ (fun v hv => hscope v (Or.inr (Or.inr (Or.inl hv)))))
  | extra hex =>
      exact .extra (ProjExtExpr.extra_rename hΓ r hex)

theorem EvalExprs.rename_scope {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {r : Ren (FSig T) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {ts : FTerm Γ exprsSort} {es : List Spec.Expr}
    (h : EvalExprs ρ₁ ts es)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig T) v ts → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExprs ρ₂ (rename (S := FSig T) r ts) es := by
  induction h with
  | nil => exact .nil
  | cons ha _ ih =>
      exact .cons (ha.rename_scope hΓ (fun v hv => hscope v (Or.inl hv)))
        (ih (fun v hv => hscope v (Or.inr (Or.inl hv))))

theorem EvalExpr.of_rename_scope {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {r : Ren (FSig T) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ₂ (rename (S := FSig T) r t) e)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig T) v t → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExpr ρ₁ t e := by
  generalize hu : rename (S := FSig T) r t = u at h
  induction h generalizing Γ ρ₁ t with
  | var hv =>
      cases t with
      | var v => cases Mettapedia.OSLF.Binding.Term.var.inj hu; exact .var ((hscope v (sameVar_self v)).trans hv)
      | op _ _ => cases hu
  | univ =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], levelSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons l .nil, hargs' =>
              have hl := (Args.cons.inj hargs').1
              rw [← hl]
              change EvalExpr ρ₁ (mkFUniv l) (.sort (denLevel (rename (S := FSig T) r l)))
              rw [denLevel_rename hΓ r l]; exact .univ
  | constant hnm =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], nameSort), ([], levelsSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons c (.cons ls .nil), hargs' =>
              have h1 := Args.cons.inj hargs'; have h2 := Args.cons.inj h1.2
              rw [← h2.1]
              change EvalExpr ρ₁ (mkFConst c ls) (.const _ (denLevels (rename (S := FSig T) r ls)))
              rw [denLevels_rename hΓ r ls]
              rw [← h1.1] at hnm
              change denName (rename (S := FSig T) r c) = SemName.embed _ at hnm
              rw [denName_rename hΓ r c] at hnm
              exact .constant hnm
  | app _ _ ihf iha =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], exprSort), ([], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons f (.cons a .nil), hargs' =>
              have h1 := Args.cons.inj hargs'; have h2 := Args.cons.inj h1.2
              exact .app (ihf hΓ (fun v hv => hscope v (Or.inl hv)) h1.1)
                (iha hΓ (fun v hv => hscope v (Or.inr (Or.inl hv))) h2.1)
  | @lam Δ' ρ' _ _ _ _ _ _ ihA ihb =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], exprSort), ([exprSort], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons A (.cons b .nil), hargs' =>
              have h1 := Args.cons.inj hargs'; have h2 := Args.cons.inj h1.2
              refine .lam (ihA hΓ (fun v hv => hscope v (Or.inl hv)) h1.1)
                (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) (fun v hv => ?_) h2.1)
              cases v with
              | zero => rfl
              | succ w =>
                  change (ρ₁ w).map Nat.succ = (ρ' (r exprSort w)).map Nat.succ
                  rw [hscope w (Or.inr (Or.inl hv))]
  | @pi Δ' ρ' _ _ _ _ _ _ ihA ihb =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], exprSort), ([exprSort], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons A (.cons b .nil), hargs' =>
              have h1 := Args.cons.inj hargs'; have h2 := Args.cons.inj h1.2
              refine .pi (ihA hΓ (fun v hv => hscope v (Or.inl hv)) h1.1)
                (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) (fun v hv => ?_) h2.1)
              cases v with
              | zero => rfl
              | succ w =>
                  change (ρ₁ w).map Nat.succ = (ρ' (r exprSort w)).map Nat.succ
                  rw [hscope w (Or.inr (Or.inl hv))]
  | proj hnm _ ihs =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], nameSort), ([], numSort), ([], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons tn (.cons i (.cons s .nil)), hargs' =>
              have h1 := Args.cons.inj hargs'
              have h2 := Args.cons.inj h1.2
              have h3 := Args.cons.inj h2.2
              rw [← h2.1]
              change EvalExpr ρ₁ (mkFProj tn i s) (.proj _ (denNum (rename (S := FSig T) r i)) _)
              rw [denNum_rename hΓ r i]
              rw [← h1.1] at hnm
              change denName (rename (S := FSig T) r tn) = SemName.embed _ at hnm
              rw [denName_rename hΓ r tn] at hnm
              exact .proj hnm (ihs hΓ (fun v hv => hscope v (Or.inr (Or.inr (Or.inl hv)))) h3.1)
  | extra hex =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          cases eq_of_heq hargs
          exact .extra (ProjExtExpr.extra_of_rename hΓ r hex)

theorem EvalExprs.of_rename_scope {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {r : Ren (FSig T) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {ts : FTerm Γ exprsSort} {es : List Spec.Expr}
    (h : EvalExprs ρ₂ (rename (S := FSig T) r ts) es)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig T) v ts → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExprs ρ₁ ts es := by
  generalize hu : rename (S := FSig T) r ts = u at h
  induction h generalizing Γ ρ₁ ts with
  | nil =>
      cases ts with
      | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [] Γ at args
          match args with | .nil => exact .nil
  | cons ha _ ih =>
      cases ts with
      | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args (FSig T) [([], exprSort), ([], exprsSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons a (.cons as .nil), hargs' =>
              have h1 := Args.cons.inj hargs'; have h2 := Args.cons.inj h1.2
              rw [← h1.1] at ha
              exact .cons (ha.of_rename_scope hΓ (fun v hv => hscope v (Or.inl hv)))
                (ih hΓ (fun v hv => hscope v (Or.inr (Or.inl hv))) h2.1)

theorem EvalExpr.of_weaken_dropZero {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) t) e) : EvalExpr ρ t e :=
  h.of_rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)

theorem EvalExprs.of_weaken_dropZero {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {ts : FTerm Γ exprsSort} {es : List Spec.Expr}
    (h : EvalExprs (dropZeroGScope ρ) (weaken (t := exprSort) ts) es) : EvalExprs ρ ts es :=
  h.of_rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)

theorem EvalExpr.liftN {Γ Δ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {r : Ren (FSig T) Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : Spec.Expr}
    (h : EvalExpr ρ₁ t e) (k : Nat)
    (hscope : ∀ (v : Var Γ exprSort) (i : Nat), FreeIn (S := FSig T) v t → ρ₁ v = some i →
      ρ₂ (r exprSort v) = some (liftVar 1 i k)) :
    EvalExpr ρ₂ (rename (S := FSig T) r t) (e.liftN 1 k) := by
  induction h generalizing Δ k with
  | var hv => exact .var (hscope _ _ (sameVar_self _) hv)
  | @univ Γ ρ l =>
      change EvalExpr ρ₂ (mkFUniv (rename (S := FSig T) r l)) (.sort (denLevel l))
      rw [← denLevel_rename hΓ r l]; exact .univ
  | @constant Γ ρ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (rename (S := FSig T) r c) (rename (S := FSig T) r ls)) (.const nm (denLevels ls))
      rw [← denLevels_rename hΓ r ls]; exact .constant ((denName_rename hΓ r c).trans hnm)
  | app _ _ ihf iha =>
      exact .app (ihf hΓ k (fun v i hv hi => hscope v i (Or.inl hv) hi))
        (iha hΓ k (fun v i hv hi => hscope v i (Or.inr (Or.inl hv)) hi))
  | @lam Γ' ρ' A b eA eb _ _ ihA ihb =>
      refine .lam (ihA hΓ k (fun v i hv hi => hscope v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) (k + 1) fun v i hv hi => ?_)
      cases v with
      | zero => change some 0 = some i at hi; cases hi; rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change (ρ₂ (r exprSort w)).map Nat.succ = some (liftVar 1 (j + 1) (k + 1))
              rw [hscope w j (Or.inr (Or.inl hv)) hw]
              simp only [Option.map_some, Option.some.injEq, liftVar]
              by_cases hjk : j < k <;> simp [hjk]; omega
  | @pi Γ' ρ' A b eA eb _ _ ihA ihb =>
      refine .pi (ihA hΓ k (fun v i hv hi => hscope v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) (k + 1) fun v i hv hi => ?_)
      cases v with
      | zero => change some 0 = some i at hi; cases hi; rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change (ρ₂ (r exprSort w)).map Nat.succ = some (liftVar 1 (j + 1) (k + 1))
              rw [hscope w j (Or.inr (Or.inl hv)) hw]
              simp only [Option.map_some, Option.some.injEq, liftVar]
              by_cases hjk : j < k <;> simp [hjk]; omega
  | @proj Γ' ρ' tn i s nm es hnm _ ihs =>
      change EvalExpr ρ₂ (mkFProj (rename (S := FSig T) r tn) (rename (S := FSig T) r i) (rename (S := FSig T) r s))
        (.proj nm (denNum i) (es.liftN 1 k))
      rw [← denNum_rename hΓ r i]
      exact .proj ((denName_rename hΓ r tn).trans hnm)
        (ihs hΓ k (fun v j hv hj => hscope v j (Or.inr (Or.inr (Or.inl hv))) hj))
  | extra hex =>
      rw [ProjExtExpr.extra_liftN k hex]
      exact .extra (ProjExtExpr.extra_rename hΓ r hex)

theorem EvalExpr.pushVar_of_not_freeIn {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {x : Var Γ exprSort} {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : Spec.Expr}
    (hno : ¬ FreeIn (S := FSig T) x t) (he : EvalExpr ρ t e) :
    EvalExpr (pushVar x ρ) t e.lift := by
  have h := he.liftN hΓ (r := fun _ v => v) (ρ₂ := pushVar x ρ) 0 fun v i hv hi => by
    have hne : sameVar v x = false := by
      cases hsv : sameVar v x with
      | false => rfl
      | true => obtain ⟨_, heqv⟩ := sameVar_eq hsv; cases heqv; exact False.elim (hno hv)
    simp [pushVar, hne, hi, liftVar, Nat.add_comm]
  rw [rename_id (S := FSig T)] at h; exact h

theorem EvalExpr.weaken_pushGScope {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : Spec.Expr} (he : EvalExpr ρ t e) :
    EvalExpr (pushGScope ρ) (weaken (t := exprSort) t) e.lift :=
  he.liftN hΓ (r := fun _ v => .succ v) (ρ₂ := pushGScope ρ) 0 fun v i _ hi => by
    change (ρ v).map Nat.succ = some (liftVar 1 i 0); simp [hi, liftVar, Nat.add_comm]

theorem EvalExpr.openAt_iff {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {x : Var Γ exprSort} {ρ : GScope Γ} {b : FTerm (exprSort :: Γ) exprSort} {e : Spec.Expr}
    (hno : ¬ FreeIn (S := FSig T) (.succ x) b) :
    EvalExpr (pushGScope ρ) b e ↔ EvalExpr (pushVar x ρ) (rename (S := FSig T) (openAt x) b) e := by
  have hscope : ∀ v : Var (exprSort :: Γ) exprSort, FreeIn (S := FSig T) v b →
      pushGScope ρ v = pushVar x ρ (openAt x exprSort v) := by
    intro v hv
    cases v with
    | zero => change some 0 = pushVar x ρ x; simp [pushVar, sameVar_self]
    | succ w =>
        have hne : sameVar w x = false := by
          cases hsv : sameVar w x with
          | false => rfl
          | true => obtain ⟨_, heqw⟩ := sameVar_eq hsv; cases heqw; exact False.elim (hno hv)
        change (ρ w).map Nat.succ = pushVar x ρ w; simp [pushVar, hne]
  exact ⟨fun h => h.rename_scope (allExpr_cons hΓ) hscope,
         fun h => h.of_rename_scope (allExpr_cons hΓ) hscope⟩

private theorem specExpr_instVar_succ (j k : Nat) (e : Spec.Expr) :
    Spec.Expr.instVar (j + 1) e (k + 1) = (Spec.Expr.instVar j e k).lift := by
  unfold Spec.Expr.instVar Spec.Expr.lift
  by_cases h1 : j < k
  · have h1' : j + 1 < k + 1 := by omega
    simp [h1, h1', Spec.Expr.liftN_bvar]
  · by_cases h2 : j = k
    · subst h2
      simp [Spec.Expr.liftN_liftN_merge e j 1 0 0 (Nat.le_refl _) (Nat.zero_le _)]
    · have h1' : ¬ j + 1 < k + 1 := by omega
      have hpos : j - 1 + 1 = j := by omega
      simp [h1, h2, h1', Spec.Expr.liftN_bvar, hpos]

theorem EvalExpr.subst0_sound {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {a : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort} {ea eb : Spec.Expr}
    (ha : EvalExpr ρ a ea) (hb : EvalExpr (pushGScope ρ) b eb) :
    EvalExpr ρ (subst0 a b) (eb.inst ea) := by
  suffices gen : ∀ {Δ Θ : Ctx (FSig T)} (hΔ : AllExpr Δ) (hΘ : AllExpr Θ)
      (k : Nat) (σ : Sub (FSig T) Δ Θ) {ρ₁ : GScope Δ} {ρ₂ : GScope Θ}
      {t : FTerm Δ exprSort} {et : Spec.Expr},
      EvalExpr ρ₁ t et →
      (∀ (v : Var Δ exprSort) (i : Nat), FreeIn (S := FSig T) v t → ρ₁ v = some i →
        EvalExpr ρ₂ (σ exprSort v) (Spec.Expr.instVar i ea k)) →
      EvalExpr ρ₂ (OSLF.Binding.bind (S := FSig T) σ t) (et.inst ea k) by
    refine gen (allExpr_cons hΓ) hΓ 0 (sub0 a) hb ?_
    intro v i _ hv
    cases v with
    | zero =>
        change some 0 = some i at hv; cases hv
        change EvalExpr ρ a (Spec.Expr.instVar 0 ea 0)
        simpa [Spec.Expr.instVar, Spec.Expr.liftN_zero] using ha
    | succ w =>
        change (ρ w).map Nat.succ = some i at hv
        cases hw : ρ w with
        | none => rw [hw] at hv; cases hv
        | some j =>
            rw [hw] at hv; cases hv
            change EvalExpr ρ (.var w) (Spec.Expr.instVar (j + 1) ea 0)
            simpa [Spec.Expr.instVar] using EvalExpr.var hw
  intro Δ Θ hΔ hΘ k σ ρ₁ ρ₂ t et ht hsub
  induction ht generalizing Θ k with
  | var hv => exact hsub _ _ (sameVar_self _) hv
  | @univ Δ ρ₁ l =>
      change EvalExpr ρ₂ (mkFUniv (OSLF.Binding.bind (S := FSig T) σ l)) (.sort (denLevel l))
      rw [← denLevel_bind hΔ σ l]; exact .univ
  | @constant Δ ρ₁ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (OSLF.Binding.bind (S := FSig T) σ c) (OSLF.Binding.bind (S := FSig T) σ ls))
        (.const nm (denLevels ls))
      rw [← denLevels_bind hΔ σ ls]
      exact .constant ((denName_bind hΔ σ c).trans hnm)
  | app _ _ ihf iha =>
      exact .app (ihf hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (iha hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inr (Or.inl hv)) hi))
  | @lam Δ' ρ' A b eA eb _ _ ihA ihb =>
      refine .lam (ihA hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΔ) (allExpr_cons hΘ) (k + 1) (liftSub σ [exprSort]) ?_)
      intro v i hv hi
      cases v with
      | zero =>
          change some 0 = some i at hi; cases hi
          simp only [Spec.Expr.instVar, Nat.zero_lt_succ, ↓reduceIte]; exact .var rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change EvalExpr (pushGScope ρ₂) (weaken (σ exprSort w)) (Spec.Expr.instVar (j + 1) ea (k + 1))
              rw [specExpr_instVar_succ]
              exact (hsub w j (Or.inr (Or.inl hv)) hw).weaken_pushGScope hΘ
  | @pi Δ' ρ' A b eA eb _ _ ihA ihb =>
      refine .pi (ihA hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΔ) (allExpr_cons hΘ) (k + 1) (liftSub σ [exprSort]) ?_)
      intro v i hv hi
      cases v with
      | zero =>
          change some 0 = some i at hi; cases hi
          simp only [Spec.Expr.instVar, Nat.zero_lt_succ, ↓reduceIte]; exact .var rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change EvalExpr (pushGScope ρ₂) (weaken (σ exprSort w)) (Spec.Expr.instVar (j + 1) ea (k + 1))
              rw [specExpr_instVar_succ]
              exact (hsub w j (Or.inr (Or.inl hv)) hw).weaken_pushGScope hΘ
  | @proj Δ' ρ' tn i s nm es hnm _ ihs =>
      change EvalExpr ρ₂
        (mkFProj (OSLF.Binding.bind (S := FSig T) σ tn) (OSLF.Binding.bind (S := FSig T) σ i)
          (OSLF.Binding.bind (S := FSig T) σ s))
        (.proj nm (denNum i) (es.inst ea k))
      rw [← denNum_bind hΔ σ i]
      exact .proj ((denName_bind hΔ σ tn).trans hnm)
        (ihs hΔ hΘ k σ (fun v j hv hj => hsub v j (Or.inr (Or.inr (Or.inl hv))) hj))
  | extra hex =>
      rw [ProjExtExpr.extra_inst ea k hex]
      exact .extra (ProjExtExpr.extra_bind hΔ σ hex)

/-- Valid telescope reading of an MM0 `scope` term into a `Spec.LocalDecl` context and scope `ρ`. -/
inductive ReadsScope {Γ : Ctx (FSig T)} :
    FTerm Γ scopeSort → List Spec.LocalDecl → GScope Γ → Prop where
  | empty : ReadsScope mkFEmpty [] (fun _ => none)
  | push {G : FTerm Γ scopeSort} {x : Var Γ exprSort} {A : FTerm Γ exprSort}
      {ΓL : List Spec.LocalDecl} {ρ : GScope Γ} {eA : Spec.Expr} :
      ReadsScope G ΓL ρ →
      ρ x = none →
      EvalExpr ρ A eA →
      ReadsScope (mkFPush G (.var x) A) (.cdecl eA :: ΓL) (pushVar x ρ)

theorem ReadsScope.freeIn_of_some {Γ : Ctx (FSig T)}
    {G : FTerm Γ scopeSort} {ΓL : List Spec.LocalDecl} {ρ : GScope Γ}
    (h : ReadsScope G ΓL ρ) {v : Var Γ exprSort} {i : Nat} (hv : ρ v = some i) :
    FreeIn (S := FSig T) v G := by
  induction h generalizing i with
  | empty => cases hv
  | @push G x A ΓL ρ eA _ _ _ ih =>
      unfold pushVar at hv
      cases hsv : sameVar v x with
      | true => exact Or.inr (Or.inl (by simpa [FreeIn, weakenVar] using hsv))
      | false =>
          rw [hsv] at hv; simp only [Bool.false_eq_true, ↓reduceIte] at hv
          cases hw : ρ v with
          | none => simp [hw] at hv
          | some j => exact Or.inl (ih hw)

theorem ReadsScope.none_of_not_freeIn {Γ : Ctx (FSig T)}
    {G : FTerm Γ scopeSort} {ΓL : List Spec.LocalDecl} {ρ : GScope Γ}
    (h : ReadsScope G ΓL ρ) {v : Var Γ exprSort} (hno : ¬ FreeIn (S := FSig T) v G) :
    ρ v = none := by
  cases hv : ρ v with
  | none => rfl
  | some i => exact False.elim (hno (h.freeIn_of_some hv))

theorem ReadsScope.weaken {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {G : FTerm Γ scopeSort} {ΓL : List Spec.LocalDecl} {ρ : GScope Γ}
    (h : ReadsScope G ΓL ρ) :
    ReadsScope (OSLF.Binding.weaken (t := exprSort) G) ΓL (dropZeroGScope ρ) := by
  induction h with
  | empty =>
      have hdrop : dropZeroGScope (fun _ : Var Γ exprSort => none) = (fun _ => none) := by
        funext v; cases v <;> rfl
      rw [hdrop]; exact .empty
  | @push G x A ΓL ρ eA _ hnone hA ih =>
      have hA' : EvalExpr (dropZeroGScope ρ) (OSLF.Binding.weaken (t := exprSort) A) eA :=
        hA.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
      have hpushEq : dropZeroGScope (pushVar x ρ) = pushVar (.succ x) (dropZeroGScope ρ) := by
        funext v; cases v <;> rfl
      rw [hpushEq]; exact .push ih hnone hA'

end ExprSemantics

/-! ## Section 5: Telescope `WalkTrace` Algebra for `projDF` -/

end BaseTheory

/-- **A literal walk** of a type over arguments, as the projection rules read a declared
telescope: each type met is literally a product, the next type is its body instantiated by the
argument, and `step` holds of each argument, with the product's domain and body. -/
def LitWalk (step : Spec.Expr → Spec.Expr → Spec.Expr → Prop) (args : List Spec.Expr)
    (eStart eEnd : Spec.Expr) : Prop :=
  ∃ (rTys stepDoms stepBodies : List Spec.Expr),
    rTys.length = args.length + 1 ∧
    stepDoms.length = args.length ∧
    stepBodies.length = args.length ∧
    rTys[0]? = some eStart ∧
    rTys[args.length]? = some eEnd ∧
    (∀ t : Fin args.length,
      rTys[t.val]? = some (.forallE (stepDoms.getD t.val (.sort .zero))
        (stepBodies.getD t.val (.sort .zero)))) ∧
    (∀ t : Fin args.length,
      rTys[t.val + 1]? = some ((stepBodies.getD t.val (.sort .zero)).inst
        (args.getD t.val (.sort .zero)))) ∧
    (∀ t : Fin args.length,
      step (args.getD t.val (.sort .zero)) (stepDoms.getD t.val (.sort .zero))
        (stepBodies.getD t.val (.sort .zero)))

theorem LitWalk.nil {step : Spec.Expr → Spec.Expr → Spec.Expr → Prop} {e : Spec.Expr} :
    LitWalk step [] e e :=
  ⟨[e], [], [], rfl, rfl, rfl, rfl, rfl, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩

theorem LitWalk.cons {step : Spec.Expr → Spec.Expr → Spec.Expr → Prop}
    {arg : Spec.Expr} {args : List Spec.Expr} {eDom eBody eNext eEnd : Spec.Expr}
    (hnext : eNext = eBody.inst arg) (hstep : step arg eDom eBody)
    (htail : LitWalk step args eNext eEnd) :
    LitWalk step (arg :: args) (.forallE eDom eBody) eEnd := by
  obtain ⟨rTys, doms, bodies, hrlen, hdlen, hblen, hr0, hrend, hlit, hinst, hst⟩ := htail
  refine ⟨.forallE eDom eBody :: rTys, eDom :: doms, eBody :: bodies,
    by simp [hrlen], by simp [hdlen], by simp [hblen], rfl, ?_, ?_, ?_, ?_⟩
  · simpa using hrend
  · intro ⟨t, ht⟩
    cases t with
    | zero => rfl
    | succ t' => simpa [List.getD] using hlit ⟨t', by simp at ht; omega⟩
  · intro ⟨t, ht⟩
    cases t with
    | zero =>
        simp only [Nat.zero_add, List.getElem?_cons_succ, hr0, List.getD, List.getElem?_cons_zero,
          Option.getD_some, Option.some.injEq]
        exact hnext
    | succ t' => simpa [List.getD] using hinst ⟨t', by simp at ht; omega⟩
  · intro ⟨t, ht⟩
    cases t with
    | zero => simpa [List.getD] using hstep
    | succ t' => simpa [List.getD] using hst ⟨t', by simp at ht; omega⟩

/-- Two literal walks in a row are one: the first over `ps`, its end the second's start, the second
over `fs`; the first walk's steps satisfy `P`, the second's `Q`. -/
theorem LitWalk.append {P Q : Spec.Expr → Spec.Expr → Spec.Expr → Prop}
    {ps fs : List Spec.Expr} {e0 e1 e2 : Spec.Expr}
    (hp : LitWalk P ps e0 e1) (hf : LitWalk Q fs e1 e2) :
    ∃ (rTys stepDoms stepBodies : List Spec.Expr),
      rTys.length = ps.length + fs.length + 1 ∧
      stepDoms.length = ps.length + fs.length ∧
      stepBodies.length = ps.length + fs.length ∧
      rTys[0]? = some e0 ∧
      rTys[ps.length + fs.length]? = some e2 ∧
      (∀ t : Fin (ps.length + fs.length),
        rTys[t.val]? = some (.forallE (stepDoms.getD t.val (.sort .zero))
          (stepBodies.getD t.val (.sort .zero)))) ∧
      (∀ t : Fin (ps.length + fs.length),
        rTys[t.val + 1]? = some ((stepBodies.getD t.val (.sort .zero)).inst
          ((ps ++ fs).getD t.val (.sort .zero)))) ∧
      (∀ t : Fin (ps.length + fs.length), t.val < ps.length →
        P ((ps ++ fs).getD t.val (.sort .zero)) (stepDoms.getD t.val (.sort .zero))
          (stepBodies.getD t.val (.sort .zero))) ∧
      (∀ t : Fin (ps.length + fs.length), ps.length ≤ t.val →
        Q ((ps ++ fs).getD t.val (.sort .zero)) (stepDoms.getD t.val (.sort .zero))
          (stepBodies.getD t.val (.sort .zero))) := by
  obtain ⟨rP, dP, bP, hrP, hdP, hbP, hrP0, hrPend, hlitP, hinstP, hstP⟩ := hp
  obtain ⟨rF, dF, bF, hrF, hdF, hbF, hrF0, hrFend, hlitF, hinstF, hstF⟩ := hf
  let rAll := rP.take ps.length ++ rF
  have hrTakeLen : (rP.take ps.length).length = ps.length := by simp [hrP]
  have hrAll_lt : ∀ k < ps.length, rAll[k]? = rP[k]? := fun k hk => by
    simp only [rAll, List.getElem?_append_left (by omega : k < (rP.take ps.length).length),
      List.getElem?_take_of_lt hk]
  have hrAll_ge : ∀ k, ps.length ≤ k → rAll[k]? = rF[k - ps.length]? := fun k hk => by
    simp only [rAll, List.getElem?_append_right (by omega : (rP.take ps.length).length ≤ k),
      hrTakeLen]
  refine ⟨rAll, dP ++ dF, bP ++ bF,
    by simp [rAll, hrTakeLen, hrF]; omega,
    by simp [hdP, hdF], by simp [hbP, hbF], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · cases hps : ps.length with
    | zero =>
        rw [hrAll_ge 0 (by omega), hps, Nat.sub_zero, hrF0]
        rw [hps] at hrPend; exact Option.some.inj (hrP0.symm.trans hrPend) ▸ rfl
    | succ m => rw [hrAll_lt 0 (by omega), hrP0]
  · rw [hrAll_ge (ps.length + fs.length) (Nat.le_add_right _ _), Nat.add_sub_cancel_left, hrFend]
  · intro ⟨t, ht⟩
    by_cases hlt : t < ps.length
    · have hr := hrAll_lt t hlt
      have hd : (dP ++ dF)[t]? = dP[t]? := List.getElem?_append_left (by omega)
      have hb : (bP ++ bF)[t]? = bP[t]? := List.getElem?_append_left (by omega)
      simpa only [List.getD, hr, hd, hb] using hlitP ⟨t, hlt⟩
    · have hge : ps.length ≤ t := by omega
      have hr := hrAll_ge t hge
      have hd : (dP ++ dF)[t]? = dF[t - ps.length]? := by
        rw [List.getElem?_append_right (by omega), hdP]
      have hb : (bP ++ bF)[t]? = bF[t - ps.length]? := by
        rw [List.getElem?_append_right (by omega), hbP]
      simpa only [List.getD, hr, hd, hb] using hlitF ⟨t - ps.length, by omega⟩
  · intro ⟨t, ht⟩
    by_cases hlt : t < ps.length
    · have hb : (bP ++ bF)[t]? = bP[t]? := List.getElem?_append_left (by omega)
      have ha : (ps ++ fs)[t]? = ps[t]? := List.getElem?_append_left hlt
      by_cases hlast : t + 1 < ps.length
      · rw [hrAll_lt (t + 1) hlast]
        simpa only [List.getD, hb, ha] using hinstP ⟨t, hlt⟩
      · have heq : t + 1 = ps.length := by omega
        rw [heq, hrAll_ge ps.length (Nat.le_refl _), Nat.sub_self, hrF0]
        have h1 := hinstP ⟨t, hlt⟩
        rw [heq, hrPend] at h1
        simpa only [List.getD, hb, ha] using h1
    · have hge : ps.length ≤ t := by omega
      have hb : (bP ++ bF)[t]? = bF[t - ps.length]? := by
        rw [List.getElem?_append_right (by omega), hbP]
      have ha : (ps ++ fs)[t]? = fs[t - ps.length]? := List.getElem?_append_right hge
      rw [hrAll_ge (t + 1) (by omega), show t + 1 - ps.length = (t - ps.length) + 1 by omega]
      simpa only [List.getD, hb, ha] using hinstF ⟨t - ps.length, by omega⟩
  · intro ⟨t, ht⟩ hlt
    dsimp only at hlt
    have hd : (dP ++ dF)[t]? = dP[t]? := List.getElem?_append_left (by omega)
    have hb : (bP ++ bF)[t]? = bP[t]? := List.getElem?_append_left (by omega)
    have ha : (ps ++ fs)[t]? = ps[t]? := List.getElem?_append_left hlt
    simpa only [List.getD, hd, hb, ha] using hstP ⟨t, hlt⟩
  · intro ⟨t, ht⟩ hge
    dsimp only at hge
    have hd : (dP ++ dF)[t]? = dF[t - ps.length]? := by
      rw [List.getElem?_append_right (by omega), hdP]
    have hb : (bP ++ bF)[t]? = bF[t - ps.length]? := by
      rw [List.getElem?_append_right (by omega), hbP]
    have ha : (ps ++ fs)[t]? = fs[t - ps.length]? := List.getElem?_append_right hge
    simpa only [List.getD, hd, hb, ha] using hstF ⟨t - ps.length, by omega⟩

/-- Two literal walks with one step condition are one walk over the joined arguments. -/
theorem LitWalk.append_same {P : Spec.Expr → Spec.Expr → Spec.Expr → Prop}
    {ps fs : List Spec.Expr} {e0 e1 e2 : Spec.Expr}
    (hp : LitWalk P ps e0 e1) (hf : LitWalk P fs e1 e2) : LitWalk P (ps ++ fs) e0 e2 := by
  obtain ⟨rTys, doms, bodies, hrl, hdl, hbl, hr0, hrend, hlit, hinst, hP, hQ⟩ := hp.append hf
  have hlen : (ps ++ fs).length = ps.length + fs.length := List.length_append
  refine ⟨rTys, doms, bodies, by rw [hlen]; exact hrl, by rw [hlen]; exact hdl,
    by rw [hlen]; exact hbl, hr0, by rw [hlen]; exact hrend, fun t => ?_, fun t => ?_,
    fun t => ?_⟩
  · exact hlit ⟨t.val, hlen ▸ t.isLt⟩
  · exact hinst ⟨t.val, hlen ▸ t.isLt⟩
  · by_cases hlt : t.val < ps.length
    · exact hP ⟨t.val, hlen ▸ t.isLt⟩ hlt
    · exact hQ ⟨t.val, hlen ▸ t.isLt⟩ (by show ps.length ≤ t.val; omega)

/-- **The walk of `projDF`**, literal, over an argument list `args`: when `guarded`, a step whose
body has the loose bound variable `0` has a proposition as its domain. -/
def WalkTrace (guarded : Bool) (E : Spec.Env) (eqs : Spec.Equation → Prop) (U : Nat)
    (ΓL : List Spec.LocalDecl) (args : List Spec.Expr) (eStart eEnd : Spec.Expr) : Prop :=
  LitWalk (fun _ d b => guarded = true → b.hasLooseBVar 0 = true →
      Spec.TypedDefEq true .strictNeverZero E eqs U .safe ΓL d d (.sort .zero))
    args eStart eEnd

/-- **The walk of `projBeta`**, literal, over the constructor's arguments: each argument is typed
at its domain. -/
def ArgTrace (E : Spec.Env) (eqs : Spec.Equation → Prop) (U : Nat)
    (ΓL : List Spec.LocalDecl) (args : List Spec.Expr) (eStart eEnd : Spec.Expr) : Prop :=
  LitWalk (fun a d _ => Spec.TypedDefEq true .strictNeverZero E eqs U .safe ΓL a a d)
    args eStart eEnd

theorem WalkTrace.nil {guarded : Bool} {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {ΓL : List Spec.LocalDecl} {e : Spec.Expr} :
    WalkTrace guarded E eqs U ΓL [] e e := LitWalk.nil

theorem WalkTrace.cons {guarded : Bool} {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {ΓL : List Spec.LocalDecl} {arg : Spec.Expr} {args : List Spec.Expr}
    {eDom eBody eNext eEnd : Spec.Expr}
    (hnext : eNext = eBody.inst arg)
    (hguard : guarded = true → eBody.hasLooseBVar 0 = true →
      Spec.TypedDefEq true .strictNeverZero E eqs U .safe ΓL eDom eDom (.sort .zero))
    (htail : WalkTrace guarded E eqs U ΓL args eNext eEnd) :
    WalkTrace guarded E eqs U ΓL (arg :: args) (.forallE eDom eBody) eEnd :=
  LitWalk.cons hnext hguard htail

theorem ArgTrace.nil {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {ΓL : List Spec.LocalDecl} {e : Spec.Expr} : ArgTrace E eqs U ΓL [] e e := LitWalk.nil

theorem ArgTrace.cons {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {ΓL : List Spec.LocalDecl} {arg : Spec.Expr} {args : List Spec.Expr}
    {eDom eBody eNext eEnd : Spec.Expr} (hnext : eNext = eBody.inst arg)
    (harg : Spec.TypedDefEq true .strictNeverZero E eqs U .safe ΓL arg arg eDom)
    (htail : ArgTrace E eqs U ΓL args eNext eEnd) :
    ArgTrace E eqs U ΓL (arg :: args) (.forallE eDom eBody) eEnd :=
  LitWalk.cons hnext harg htail

theorem ArgTrace.append {E : Spec.Env} {eqs : Spec.Equation → Prop} {U : Nat}
    {ΓL : List Spec.LocalDecl} {ps fs : List Spec.Expr} {e0 e1 e2 : Spec.Expr}
    (hp : ArgTrace E eqs U ΓL ps e0 e1) (hf : ArgTrace E eqs U ΓL fs e1 e2) :
    ArgTrace E eqs U ΓL (ps ++ fs) e0 e2 := LitWalk.append_same hp hf

/-! ## Section 6: Semantic Interpretation of All Claim Heads and `dummySite_sound` -/

/-- Extra claim heads (term ID `≥ 59`) extending `semClaimTerm`. -/
class ProjExtClaims (T : Theory) [ProjExtBase T] [ProjExtExpr T] where
  semExtraClaim : (E : Spec.Env) → (eqs : Spec.Equation → Prop) →
    ∀ {Γ : Ctx (FSig T)}, (op : MM0Op T claimSort) → Args (FSig T) op.arity Γ → Prop
  extraClaim_of_weaken : ∀ (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (_ : AllExpr Γ)
    {op : MM0Op T claimSort} {args : Args (FSig T) op.arity Γ},
    semExtraClaim E eqs op (renameArgs (S := FSig T) (Δ := exprSort :: Γ) (fun _ v => .succ v) args) →
    semExtraClaim E eqs op args
  conjId? : Option {id : Nat // 59 ≤ id} := none

section ClaimSemantics
variable {T : Theory} [B : ProjExtBase T] [X : ProjExtExpr T] [C : ProjExtClaims T]

abbrev semClaimWith (conjSem : ∀ {Γ : Ctx (FSig T)}, FTerm Γ claimSort → Prop)
    (E : Spec.Env) (eqs : Spec.Equation → Prop) {Γ : Ctx (FSig T)} :
    FTerm Γ claimSort → Prop
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      match op.id with
      | 25 => -- atBit (m: mask) (i: num) (a: level)
          if h : op.arity = [([], maskSort), ([], numSort), ([], levelSort)] then
            let xs := h ▸ args'
            let m := argHead0 xs
            let i := argHead0 (argTail xs)
            let a := argHead0 (argTail (argTail xs))
            ∃ b : Bool, (denMask m)[denNum i]? = some b ∧
              denLevel a = if b then .succ (.param (denNum i)) else .zero
          else False
      | 26 => -- vanishes (a: level)
          if h : op.arity = [([], levelSort)] then
            let a := argHead0 (h ▸ args')
            ∀ ns : List Nat, (denLevel a).eval ns = 0
          else False
      | 27 => -- positive (a: level)
          if h : op.arity = [([], levelSort)] then
            let a := argHead0 (h ▸ args')
            ∀ ns : List Nat, 0 < (denLevel a).eval ns
          else False
      | 28 => -- successor (a b: level)
          if h : op.arity = [([], levelSort), ([], levelSort)] then
            let xs := h ▸ args'
            let a := argHead0 xs
            let b := argHead0 (argTail xs)
            ∀ ns : List Nat, (denLevel b).eval ns = (denLevel a).eval ns + 1
          else False
      | 29 => -- branch (m: mask) (a x: level)
          if h : op.arity = [([], maskSort), ([], levelSort), ([], levelSort)] then
            let xs := h ▸ args'
            let m := argHead0 xs
            let a := argHead0 (argTail xs)
            let x := argHead0 (argTail (argTail xs))
            (denLevel a).WF (denMask m).length ∧
            ∀ ns : List Nat, Universe.agrees ns 0 (denMask m) →
              (denLevel x).eval (ns.map Nat.pred) = (denLevel a).eval ns
          else False
      | 30 => -- le (a b: level)
          if h : op.arity = [([], levelSort), ([], levelSort)] then
            let xs := h ▸ args'
            let a := argHead0 xs
            let b := argHead0 (argTail xs)
            ∀ ns : List Nat, (denLevel a).eval ns ≤ (denLevel b).eval ns
          else False
      | 31 => -- split (k: num) (m: mask) (a b: level)
          if h : op.arity = [([], numSort), ([], maskSort), ([], levelSort), ([], levelSort)] then
            let xs := h ▸ args'
            let k := argHead0 xs
            let m := argHead0 (argTail xs)
            let a := argHead0 (argTail (argTail xs))
            let b := argHead0 (argTail (argTail (argTail xs)))
            (denLevel a).WF (denNum k + (denMask m).length) ∧
            (denLevel b).WF (denNum k + (denMask m).length) ∧
            ∀ ns : List Nat, Universe.agrees ns (denNum k) (denMask m) →
              (denLevel a).eval ns = (denLevel b).eval ns
          else False
      | 32 => -- equiv (n: num) (a b: level)
          if h : op.arity = [([], numSort), ([], levelSort), ([], levelSort)] then
            let xs := h ▸ args'
            let n := argHead0 xs
            let a := argHead0 (argTail xs)
            let b := argHead0 (argTail (argTail xs))
            (denLevel a).WF (denNum n) ∧ (denLevel b).WF (denNum n) ∧ denLevel a ≈ denLevel b
          else False
      | 33 => -- below (i n: num)
          if h : op.arity = [([], numSort), ([], numSort)] then
            let xs := h ▸ args'
            let i := argHead0 xs
            let n := argHead0 (argTail xs)
            denNum i < denNum n
          else False
      | 34 => -- sameLevels (n k: num) (xs ys: levels)
          if h : op.arity = [([], numSort), ([], numSort), ([], levelsSort), ([], levelsSort)] then
            let as0 := h ▸ args'
            let n := argHead0 as0
            let k := argHead0 (argTail as0)
            let xs := argHead0 (argTail (argTail as0))
            let ys := argHead0 (argTail (argTail (argTail as0)))
            (denLevels xs).length = denNum k ∧ (denLevels ys).length = denNum k ∧
            (∀ l ∈ denLevels xs, l.WF (denNum n)) ∧ (∀ l ∈ denLevels ys, l.WF (denNum n)) ∧
            List.Forall₂ (· ≈ ·) (denLevels xs) (denLevels ys)
          else False
      | 35 => -- select (xs: levels) (i: num) (a: level)
          if h : op.arity = [([], levelsSort), ([], numSort), ([], levelSort)] then
            let as0 := h ▸ args'
            let xs := argHead0 as0
            let i := argHead0 (argTail as0)
            let a := argHead0 (argTail (argTail as0))
            denLevel a = (denLevels xs).getD (denNum i) .zero
          else False
      | 36 => -- inst (xs: levels) (a b: level)
          if h : op.arity = [([], levelsSort), ([], levelSort), ([], levelSort)] then
            let as0 := h ▸ args'
            let xs := argHead0 as0
            let a := argHead0 (argTail as0)
            let b := argHead0 (argTail (argTail as0))
            denLevel b = (denLevel a).inst (denLevels xs)
          else False
      | 37 => -- instList (xs ys zs: levels)
          if h : op.arity = [([], levelsSort), ([], levelsSort), ([], levelsSort)] then
            let as0 := h ▸ args'
            let xs := argHead0 as0
            let ys := argHead0 (argTail as0)
            let zs := argHead0 (argTail (argTail as0))
            denLevels zs = (denLevels ys).map (·.inst (denLevels xs))
          else False
      | 38 => -- instExpr (ls: levels) (a b: expr)
          if h : op.arity = [([], levelsSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let ls := argHead0 as0
            let a := argHead0 (argTail as0)
            let b := argHead0 (argTail (argTail as0))
            ∀ (ρ : GScope Γ) (e : Spec.Expr),
              EvalExpr ρ a e → EvalExpr ρ b (e.instL (denLevels ls))
          else False
      | 39 => -- subst {x: expr} (a: expr) (b: expr x) (r: expr)
          if h : op.arity = [([], exprSort), ([exprSort], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let a := argHead0 as0
            let b := argHead (argTail as0)
            let r := argHead0 (argTail (argTail as0))
            r = subst0 a b
          else False
      | 40 => -- has (E: world) (c: name) (k: num) (A: expr)
          if h : op.arity = [([], worldSort), ([], nameSort), ([], numSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let c := argHead0 (argTail as0)
            let k := argHead0 (argTail (argTail as0))
            let A := argHead0 (argTail (argTail (argTail as0)))
            ∃ (nm : Lean.Name) (ci : Spec.ConstInfo),
              denName c = SemName.embed nm ∧ E.lookup nm = some ci ∧
              Spec.constAllowed .safe ci ∧ ci.uvars = denNum k ∧
              ci.type.ClosedN 0 ∧ ci.type.LevelWF ci.uvars ∧
              ∀ ρ : GScope Γ, EvalExpr ρ A ci.type
          else False
      | 41 => -- equation (E: world) (k: num) (a b T: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], exprSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let k := argHead0 (argTail as0)
            let a := argHead0 (argTail (argTail as0))
            let b := argHead0 (argTail (argTail (argTail as0)))
            let T := argHead0 (argTail (argTail (argTail (argTail as0))))
            ∃ (ea eb eT : Spec.Expr),
              ea.ClosedN 0 ∧ eb.ClosedN 0 ∧ eT.ClosedN 0 ∧
              (∀ ρ : GScope Γ, EvalExpr ρ a ea) ∧
              (∀ ρ : GScope Γ, EvalExpr ρ b eb) ∧
              (∀ ρ : GScope Γ, EvalExpr ρ T eT) ∧
              ((∃ (c : Lean.Name) (ci : Spec.ConstInfo),
                  E.lookup c = some ci ∧ Spec.constAllowed .safe ci ∧
                  ci.uvars = denNum k ∧ ci.deltaValue? = some eb ∧
                  ea = .const c (VLevel.params ci.uvars) ∧ ci.type = eT ∧
                  ci.type.LevelWF ci.uvars ∧ eb.LevelWF ci.uvars) ∨
               (∃ df : Spec.Equation,
                  eqs df ∧ Spec.eqAllowed .safe df ∧ df.uvars = denNum k ∧
                  df.lhs = ea ∧ df.rhs = eb ∧ df.type = eT ∧
                  df.lhs.LevelWF df.uvars ∧ df.rhs.LevelWF df.uvars ∧ df.type.LevelWF df.uvars))
          else False
      | 42 => -- lookup (G: scope) (x A: expr)
          if h : op.arity = [([], scopeSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let G := argHead0 as0
            let x := argHead0 (argTail as0)
            let A := argHead0 (argTail (argTail as0))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ),
              ReadsScope G ΓL ρ →
              ∃ (i : Nat) (eA : Spec.Expr),
                EvalExpr ρ x (.bvar i) ∧ EvalExpr ρ A eA ∧ Spec.LocalTyLookup ΓL i eA
          else False
      | 43 => -- eq (E: world) (n: num) (G: scope) (a b A: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let a := argHead0 (argTail (argTail (argTail as0)))
            let b := argHead0 (argTail (argTail (argTail (argTail as0))))
            let A := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ),
              ReadsScope G ΓL ρ →
              ∃ (ea eb eA : Spec.Expr),
                EvalExpr ρ a ea ∧ EvalExpr ρ b eb ∧ EvalExpr ρ A eA ∧
                Spec.TypedDefEq true .strictNeverZero E eqs (denNum n) .safe ΓL ea eb eA
          else False
      | 44 => -- alpha (a b: expr)
          if h : op.arity = [([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let a := argHead0 as0
            let b := argHead0 (argTail as0)
            a = b
          else False
      | 46 => -- fstep (E: world) (n: num) (G: scope) (r P: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort),
                             ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let r := argHead0 (argTail (argTail (argTail as0)))
            let P := argHead0 (argTail (argTail (argTail (argTail as0))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (er : Spec.Expr),
              ReadsScope G ΓL ρ → EvalExpr ρ r er →
              ∃ (eD eB : Spec.Expr), er = .forallE eD eB ∧ EvalExpr ρ P er ∧
                (eB.hasLooseBVar 0 = true →
                  Spec.TypedDefEq true .strictNeverZero E eqs (denNum n) .safe ΓL eD eD (.sort .zero))
          else False
      | 49 => -- appList (k: num) (h: expr) (as: exprs) (r: expr)
          if h : op.arity = [([], numSort), ([], exprSort), ([], exprsSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let k := argHead0 as0
            let hd := argHead0 (argTail as0)
            let xs := argHead0 (argTail (argTail as0))
            let r := argHead0 (argTail (argTail (argTail as0)))
            ∀ (ρ : GScope Γ) (er : Spec.Expr),
              EvalExpr ρ r er →
              ∃ (eh : Spec.Expr) (exs : List Spec.Expr),
                EvalExpr ρ hd eh ∧ EvalExprs ρ xs exs ∧ exs.length = denNum k ∧ er = eh.appN exs
          else False
      | 50 => -- nthExpr (i: num) (as: exprs) (v: expr)
          if h : op.arity = [([], numSort), ([], exprsSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let i := argHead0 as0
            let xs := argHead0 (argTail as0)
            let v := argHead0 (argTail (argTail as0))
            ∀ (ρ : GScope Γ) (exs : List Spec.Expr),
              EvalExprs ρ xs exs →
              ∃ ev : Spec.Expr, EvalExpr ρ v ev ∧ exs[denNum i]? = some ev
          else False
      | 51 => -- appProjs (tn: name) (e: expr) (j nF: num) (h r: expr)
          if h : op.arity = [([], nameSort), ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let tn := argHead0 as0
            let e := argHead0 (argTail as0)
            let j := argHead0 (argTail (argTail as0))
            let nF := argHead0 (argTail (argTail (argTail as0)))
            let hd := argHead0 (argTail (argTail (argTail (argTail as0))))
            let r := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            ∀ (ρ : GScope Γ) (nm : Lean.Name) (ee er : Spec.Expr),
              denName tn = SemName.embed nm → EvalExpr ρ e ee → EvalExpr ρ r er →
              ∃ eh : Spec.Expr,
                denNum j ≤ denNum nF ∧ EvalExpr ρ hd eh ∧
                er = eh.appN ((List.range (denNum nF - denNum j)).map fun t => .proj nm (denNum j + t) ee)
          else False
      | 52 => -- structInfo (E: world) (tn ctor: name) (nL nP nI nF: num) (ctorTy: expr)
              --   (lT: level)
          if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort), ([], numSort),
                             ([], numSort), ([], numSort), ([], numSort), ([], exprSort),
                             ([], levelSort)] then
            let as0 := h ▸ args'
            let tn := argHead0 (argTail as0)
            let ctor := argHead0 (argTail (argTail as0))
            let nL := argHead0 (argTail (argTail (argTail as0)))
            let nP := argHead0 (argTail (argTail (argTail (argTail as0))))
            let nI := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            let nF := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail as0))))))
            let ctorTy :=
              argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0)))))))
            let lT := argHead0
              (argTail (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0))))))))
            ∃ (nmT nmC : Lean.Name) (ΓT ΔC : List Spec.Expr) (BC : Spec.Expr) (nN : Nat)
              (allNms : List Lean.Name) (isRec isRefl uInd uCtor : Bool),
              denName tn = SemName.embed nmT ∧ denName ctor = SemName.embed nmC ∧
              E.lookup nmT = some (.inductInfo nmT (denNum nL)
                (Spec.Expr.forallTel ΓT (.sort (denLevel lT))) (denNum nP) (denNum nI) nN allNms
                [nmC] isRec isRefl uInd) ∧
              E.lookup nmC = some (.ctorInfo nmC (denNum nL) (Spec.Expr.forallTel ΔC BC) nmT 0
                (denNum nP) (denNum nF) uCtor) ∧
              ΓT.length = denNum nP + denNum nI ∧ ΔC.length = denNum nP + denNum nF ∧
              (Spec.Expr.forallTel ΔC BC).ClosedN 0 ∧
              (Spec.Expr.forallTel ΔC BC).LevelWF (denNum nL) ∧
              ∀ ρ : GScope Γ, EvalExpr ρ ctorTy (Spec.Expr.forallTel ΔC BC)
          else False
      | 53 => -- structEtaInfo (E: world) (tn ctor: name) (nL nP nF: num)
          if h : op.arity = [([], worldSort), ([], nameSort), ([], nameSort),
                             ([], numSort), ([], numSort), ([], numSort)] then
            let as0 := h ▸ args'
            let tn := argHead0 (argTail as0)
            let ctor := argHead0 (argTail (argTail as0))
            let nL := argHead0 (argTail (argTail (argTail as0)))
            let nP := argHead0 (argTail (argTail (argTail (argTail as0))))
            let nF := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            ∃ (nmT nmC : Lean.Name) (ΓT ΔC : List Spec.Expr) (lT : VLevel) (BC : Spec.Expr)
              (nN : Nat) (allNms : List Lean.Name) (isRefl uInd uCtor : Bool),
              denName tn = SemName.embed nmT ∧ denName ctor = SemName.embed nmC ∧
              E.lookup nmT = some (.inductInfo nmT (denNum nL) (Spec.Expr.forallTel ΓT (.sort lT))
                (denNum nP) 0 nN allNms [nmC] false isRefl uInd) ∧
              E.lookup nmC = some (.ctorInfo nmC (denNum nL) (Spec.Expr.forallTel ΔC BC) nmT 0
                (denNum nP) (denNum nF) uCtor) ∧
              ΓT.length = denNum nP ∧ ΔC.length = denNum nP + denNum nF
          else False
      | 54 => -- walkParams (E: world) (n: num) (G: scope) (k: num) (ps: exprs) (r rOut: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], numSort),
                             ([], exprsSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let k := argHead0 (argTail (argTail (argTail as0)))
            let ps := argHead0 (argTail (argTail (argTail (argTail as0))))
            let r := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            let rOut := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail as0))))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (eps : List Spec.Expr) (er : Spec.Expr),
              ReadsScope G ΓL ρ → EvalExprs ρ ps eps → EvalExpr ρ r er →
              eps.length = denNum k ∧
              ∃ erOut : Spec.Expr, EvalExpr ρ rOut erOut ∧
                WalkTrace false E eqs (denNum n) ΓL eps er erOut
          else False
      | 55 => -- walkFields (E: world) (n: num) (G: scope) (tn: name) (s: expr) (j i: num) (r rOut: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], nameSort),
                             ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let tn := argHead0 (argTail (argTail (argTail as0)))
            let s := argHead0 (argTail (argTail (argTail (argTail as0))))
            let j := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            let i := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail as0))))))
            let r := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0)))))))
            let rOut := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0))))))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (nm : Lean.Name) (es er : Spec.Expr),
              ReadsScope G ΓL ρ → denName tn = SemName.embed nm → EvalExpr ρ s es → EvalExpr ρ r er →
              denNum j ≤ denNum i ∧
              ∃ erOut : Spec.Expr, EvalExpr ρ rOut erOut ∧
                WalkTrace false E eqs (denNum n) ΓL
                  ((List.range (denNum i - denNum j)).map fun t => .proj nm (denNum j + t) es)
                  er erOut
          else False
      | 56 => -- walkFieldsG (E: world) (n: num) (G: scope) (tn: name) (s: expr) (j i: num) (r rOut: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], nameSort),
                             ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let tn := argHead0 (argTail (argTail (argTail as0)))
            let s := argHead0 (argTail (argTail (argTail (argTail as0))))
            let j := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            let i := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail as0))))))
            let r := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0)))))))
            let rOut := argHead0 (argTail (argTail (argTail (argTail (argTail (argTail (argTail (argTail as0))))))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (nm : Lean.Name) (es er : Spec.Expr),
              ReadsScope G ΓL ρ → denName tn = SemName.embed nm → EvalExpr ρ s es → EvalExpr ρ r er →
              denNum j ≤ denNum i ∧
              ∃ erOut : Spec.Expr, EvalExpr ρ rOut erOut ∧
                WalkTrace true E eqs (denNum n) ΓL
                  ((List.range (denNum i - denNum j)).map fun t => .proj nm (denNum j + t) es)
                  er erOut
          else False
      | 57 => -- neverZero (l: level)
          if h : op.arity = [([], levelSort)] then
            let l := argHead0 (h ▸ args')
            Spec.levelNeverZero (denLevel l) = true
          else False
      | 58 => -- walkArgs (E: world) (n: num) (G: scope) (as: exprs) (r rOut: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprsSort),
                             ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let xs := argHead0 (argTail (argTail (argTail as0)))
            let r := argHead0 (argTail (argTail (argTail (argTail as0))))
            let rOut := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            ∀ (ΓL : List Spec.LocalDecl) (ρ : GScope Γ) (eas : List Spec.Expr) (er : Spec.Expr),
              ReadsScope G ΓL ρ → EvalExprs ρ xs eas → EvalExpr ρ r er →
              ∃ erOut : Spec.Expr, EvalExpr ρ rOut erOut ∧
                ArgTrace E eqs (denNum n) ΓL eas er erOut
          else False
      | _ =>
          if C.conjId?.map Subtype.val = some op.id then
            if h : op.arity = [([], claimSort), ([], claimSort)] then
              match h ▸ args' with
              | .cons p (.cons q .nil) => conjSem p ∧ conjSem q
            else False
          else ProjExtClaims.semExtraClaim E eqs op args'
  | _ => False

def semClaimConj (E : Spec.Env) (eqs : Spec.Equation → Prop) {Γ : Ctx (FSig T)} :
    FTerm Γ claimSort → Prop
  | .op (.inl (.inl op)) args =>
      let args' : Args (FSig T) op.arity Γ := args
      if C.conjId?.map Subtype.val = some op.id then
        if h : op.arity = [([], claimSort), ([], claimSort)] then
          match _hargs : h ▸ args' with
          | .cons p (.cons q .nil) => semClaimConj E eqs p ∧ semClaimConj E eqs q
        else False
      else semClaimWith (fun _ => False) E eqs (.op (.inl (.inl op)) args)
  | _ => False
termination_by t => termSize t
decreasing_by
  · exact (termSize_cons2 h args _hargs).1
  · exact (termSize_cons2 h args _hargs).2

def semClaimTerm (E : Spec.Env) (eqs : Spec.Equation → Prop) {Γ : Ctx (FSig T)} :
    FTerm Γ claimSort → Prop :=
  semClaimWith (semClaimConj E eqs) E eqs

theorem semClaimConj_eq_semClaimTerm (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (t : FTerm Γ claimSort) :
    semClaimConj E eqs t = semClaimTerm E eqs t := by
  cases t with
  | var _ => rw [semClaimConj.eq_def]; rfl
  | op o args =>
      cases o with
      | inr _ => rw [semClaimConj.eq_def]; rfl
      | inl o1 =>
          cases o1 with
          | inr _ => rw [semClaimConj.eq_def]; rfl
          | inl op =>
              rw [semClaimConj.eq_def]
              dsimp only
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only
              by_cases hc : C.conjId?.map Subtype.val = some id
              · have hge : 59 ≤ id := by
                  cases hci : C.conjId? with
                  | none => simp [hci] at hc
                  | some v => simp [hci] at hc; subst hc; exact v.2
                rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
                unfold semClaimTerm semClaimWith
                dsimp only
                have hne : ∀ k < 59, id ≠ k := fun k hk => by omega
                symm
                split
                all_goals first
                  | exact False.elim (hne _ (by decide) rfl)
                  | (rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
                     by_cases har' : ar = [([], claimSort), ([], claimSort)]
                     · subst har'; match args with | .cons _ (.cons _ .nil) => rfl
                     · simp only [har', ↓reduceDIte])
              · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
                unfold semClaimTerm semClaimWith
                dsimp only
                have hstep :
                    (if C.conjId?.map Subtype.val = some id then
                      if h : ar = [([], claimSort), ([], claimSort)] then
                        match h ▸ args with | .cons _ (.cons _ .nil) => False ∧ False
                      else False
                    else ProjExtClaims.semExtraClaim E eqs ⟨id, decl, hf, hr, ar, har⟩ args) =
                    (if C.conjId?.map Subtype.val = some id then
                      if h : ar = [([], claimSort), ([], claimSort)] then
                        match h ▸ args with
                        | .cons p (.cons q .nil) => semClaimConj E eqs p ∧ semClaimConj E eqs q
                      else False
                    else ProjExtClaims.semExtraClaim E eqs ⟨id, decl, hf, hr, ar, har⟩ args) := by
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hc), ite_eq_right_of_eq_false _ _ (eq_false hc)]
                rw [hstep]

def semJudgment (E : Spec.Env) (eqs : Spec.Equation → Prop) (j : (FJudgment T)) : Prop :=
  match j with
  | ⟨hd, _, .cons t .nil⟩ =>
      semClaimTerm E eqs ((congrArg Subtype.val (mm0Head_eq_claimHead hd)) ▸ t)

def semClaim (E : Spec.Env) (eqs : Spec.Equation → Prop)
    (j : { j : (FJudgment T) // AllExpr j.context }) : Prop :=
  semJudgment E eqs j.val

/-- **Table-generated per-axiom soundness obligation** directly against `T.theoremSignature id`
(zero restated axioms). -/
def AxiomSoundAt (T : Theory) [ProjExtBase T] [ProjExtExpr T] [ProjExtClaims T]
    (E : Spec.Env) (eqs : Spec.Equation → Prop) (id : Nat) : Prop :=
  ∀ (ax : TheoremDecl) (_ : T.theoremSignature id = some ax)
    (Γ : Ctx (mm0Sig T)) (_ : AllExpr Γ)
    (assign : BoundAssign T ax Γ) (hHead : MM0Head T)
    (ok : (axiomRule? T ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame (S_world T)).arity),
    (∀ p ∈ (liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment E eqs (p.instantiate σ)) →
    semJudgment E eqs ((liftRule B_world ((axiomRule? T ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)

theorem dummySite_sound_with
    (conjSem : ∀ {Γ : Ctx (FSig T)}, FTerm Γ claimSort → Prop)
    (hconjW : ∀ {Γ : Ctx (FSig T)}, AllExpr Γ → ∀ {t : FTerm Γ claimSort},
      conjSem (weaken (t := exprSort) t) → conjSem t)
    (E : Spec.Env) (eqs : Spec.Equation → Prop) {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {t : FTerm Γ claimSort}
    (hprem : semClaimWith conjSem E eqs (weaken (t := exprSort) t)) :
    semClaimWith conjSem E eqs t := by
  cases t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => exact hprem
          | inl op =>
              simp only [semClaimWith, weaken, rename] at hprem ⊢
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              split at hprem
              · by_cases h : ar = [([], maskSort), ([], numSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons m (.cons i (.cons a .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denMask_rename hΓ, denNum_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons a .nil, hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons] at hprem ⊢
                      rwa [denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons a .nil, hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons] at hprem ⊢
                      rwa [denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons a (.cons b .nil), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], maskSort), ([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons m (.cons a (.cons x .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denMask_rename hΓ, denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons a (.cons b .nil), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], maskSort), ([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons k (.cons m (.cons a (.cons b .nil))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denNum_rename hΓ, denMask_rename hΓ, denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons n (.cons a (.cons b .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denNum_rename hΓ, denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], numSort)]
                · subst h
                  match args, hprem with
                  | .cons i (.cons n .nil), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denNum_rename hΓ, denNum_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], numSort), ([], levelsSort), ([], levelsSort)]
                · subst h
                  match args, hprem with
                  | .cons n (.cons k (.cons xs (.cons ys .nil))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denNum_rename hΓ, denNum_rename hΓ, denLevels_rename hΓ, denLevels_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelsSort), ([], numSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons xs (.cons i (.cons a .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denLevels_rename hΓ, denNum_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelsSort), ([], levelSort), ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons xs (.cons a (.cons b .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denLevels_rename hΓ, denLevel_rename hΓ, denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelsSort), ([], levelsSort), ([], levelsSort)]
                · subst h
                  match args, hprem with
                  | .cons xs (.cons ys (.cons zs .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denLevels_rename hΓ, denLevels_rename hΓ, denLevels_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], levelsSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons ls (.cons a (.cons b .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denLevels_rename hΓ] at hprem
                      intro ρ e ha
                      have ha' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) a) e :=
                        ha.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      exact (hprem (dropZeroGScope ρ) e ha').of_weaken_dropZero hΓ
                · simp [h] at hprem
              · by_cases h : ar = [([], exprSort), ([exprSort], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons a (.cons b (.cons r .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argHead_cons, argTail_cons] at hprem ⊢
                      exact weaken_inj (S := FSig T) (hprem.trans (weaken_subst0 a b).symm)
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], nameSort), ([], numSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons c (.cons k (.cons A .nil))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denName_rename hΓ, denNum_rename hΓ] at hprem
                      obtain ⟨nm, ci, hnm, hlk, hall, huv, hcl, hlwf, hA⟩ := hprem
                      exact ⟨nm, ci, hnm, hlk, hall, huv, hcl, hlwf,
                        fun ρ => (hA (dropZeroGScope ρ)).of_weaken_dropZero hΓ⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], exprSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons k (.cons a (.cons b (.cons T .nil)))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      obtain ⟨ea, eb, eT, cl1, cl2, cl3, ha, hb, hT, hdisj⟩ := hprem
                      exact ⟨ea, eb, eT, cl1, cl2, cl3,
                        fun ρ => (ha (dropZeroGScope ρ)).of_weaken_dropZero hΓ,
                        fun ρ => (hb (dropZeroGScope ρ)).of_weaken_dropZero hΓ,
                        fun ρ => (hT (dropZeroGScope ρ)).of_weaken_dropZero hΓ, hdisj⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], scopeSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons G (.cons x (.cons A .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      intro ΓL ρ hG
                      obtain ⟨i, eA, hx, hA, hlk⟩ := hprem ΓL (dropZeroGScope ρ) (hG.weaken hΓ)
                      exact ⟨i, eA, hx.of_weaken_dropZero hΓ, hA.of_weaken_dropZero hΓ, hlk⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons a (.cons b (.cons A .nil))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      intro ΓL ρ hG
                      obtain ⟨ea, eb, eA, ha, hb, hA, hdef⟩ := hprem ΓL (dropZeroGScope ρ) (hG.weaken hΓ)
                      exact ⟨ea, eb, eA, ha.of_weaken_dropZero hΓ, hb.of_weaken_dropZero hΓ,
                        hA.of_weaken_dropZero hΓ, hdef⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons a (.cons b .nil), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      exact weaken_inj (S := FSig T) hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort),
                                   ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons r (.cons P .nil)))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons]
                        at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      intro ΓL ρ er hG hrE
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨eD, eB, heq, hPE, hgd⟩ :=
                        hprem ΓL (dropZeroGScope ρ) er (hG.weaken hΓ) hr'
                      exact ⟨eD, eB, heq, hPE.of_weaken_dropZero hΓ, hgd⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], exprSort), ([], exprsSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons k (.cons hd (.cons xs (.cons r .nil))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      intro ρ er hrE
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨eh, exs, hhd, hxs, hlen, heq⟩ := hprem (dropZeroGScope ρ) er hr'
                      exact ⟨eh, exs, hhd.of_weaken_dropZero hΓ, hxs.of_weaken_dropZero hΓ, hlen, heq⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], numSort), ([], exprsSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons i (.cons xs (.cons v .nil)), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      intro ρ exs hxs
                      have hxs' : EvalExprs (dropZeroGScope ρ) (weaken (t := exprSort) xs) exs :=
                        hxs.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨ev, hv, hget⟩ := hprem (dropZeroGScope ρ) exs hxs'
                      exact ⟨ev, hv.of_weaken_dropZero hΓ, hget⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], nameSort), ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons tn (.cons e (.cons j (.cons nF (.cons hd (.cons r .nil))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denName_rename hΓ, denNum_rename hΓ, denNum_rename hΓ] at hprem
                      intro ρ nm ee er hnm heE hrE
                      have he' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) e) ee :=
                        heE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨eh, hle, hhd, heq⟩ := hprem (dropZeroGScope ρ) nm ee er hnm he' hr'
                      exact ⟨eh, hle, hhd.of_weaken_dropZero hΓ, heq⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], nameSort), ([], nameSort), ([], numSort),
                                   ([], numSort), ([], numSort), ([], numSort), ([], exprSort),
                                   ([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons tn (.cons ctor (.cons nL (.cons nP (.cons nI (.cons nF
                      (.cons ctorTy (.cons lT .nil)))))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons]
                        at hprem ⊢
                      rw [denName_rename hΓ, denName_rename hΓ, denNum_rename hΓ, denNum_rename hΓ,
                          denNum_rename hΓ, denNum_rename hΓ, denLevel_rename hΓ] at hprem
                      obtain ⟨nmT, nmC, ΓT, ΔC, BC, nN, allNms, isRec, isRefl, uInd, uCtor,
                        hT, hC, hlkT, hlkC, hΓT, hΔC, hcl, hlwf, hct⟩ := hprem
                      exact ⟨nmT, nmC, ΓT, ΔC, BC, nN, allNms, isRec, isRefl, uInd, uCtor,
                        hT, hC, hlkT, hlkC, hΓT, hΔC, hcl, hlwf,
                        fun ρ => (hct (dropZeroGScope ρ)).of_weaken_dropZero hΓ⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], nameSort), ([], nameSort),
                                   ([], numSort), ([], numSort), ([], numSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons tn (.cons ctor (.cons nL (.cons nP (.cons nF .nil))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rwa [denName_rename hΓ, denName_rename hΓ, denNum_rename hΓ, denNum_rename hΓ,
                           denNum_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], numSort),
                                   ([], exprsSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons k (.cons ps (.cons r (.cons rOut .nil)))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ, denNum_rename hΓ] at hprem
                      intro ΓL ρ eps er hG hps hrE
                      have hps' : EvalExprs (dropZeroGScope ρ) (weaken (t := exprSort) ps) eps :=
                        hps.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨hlen, erOut, hro, htr⟩ := hprem ΓL (dropZeroGScope ρ) eps er (hG.weaken hΓ) hps' hr'
                      exact ⟨hlen, erOut, hro.of_weaken_dropZero hΓ, htr⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], nameSort),
                                   ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons tn (.cons s (.cons j (.cons i (.cons r (.cons rOut .nil)))))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ, denName_rename hΓ, denNum_rename hΓ, denNum_rename hΓ] at hprem
                      intro ΓL ρ nm es er hG hnm hsE hrE
                      have hs' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) s) es :=
                        hsE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨hle, erOut, hro, htr⟩ := hprem ΓL (dropZeroGScope ρ) nm es er (hG.weaken hΓ) hnm hs' hr'
                      exact ⟨hle, erOut, hro.of_weaken_dropZero hΓ, htr⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], nameSort),
                                   ([], exprSort), ([], numSort), ([], numSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons tn (.cons s (.cons j (.cons i (.cons r (.cons rOut .nil)))))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ, denName_rename hΓ, denNum_rename hΓ, denNum_rename hΓ] at hprem
                      intro ΓL ρ nm es er hG hnm hsE hrE
                      have hs' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) s) es :=
                        hsE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨hle, erOut, hro, htr⟩ := hprem ΓL (dropZeroGScope ρ) nm es er (hG.weaken hΓ) hnm hs' hr'
                      exact ⟨hle, erOut, hro.of_weaken_dropZero hΓ, htr⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], levelSort)]
                · subst h
                  match args, hprem with
                  | .cons l .nil, hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons] at hprem ⊢
                      rwa [denLevel_rename hΓ] at hprem
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprsSort),
                                   ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons n (.cons G (.cons xs (.cons r (.cons rOut .nil))))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons]
                        at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      intro ΓL ρ eas er hG hxs hrE
                      have hxs' : EvalExprs (dropZeroGScope ρ) (weaken (t := exprSort) xs) eas :=
                        hxs.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      have hr' : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) r) er :=
                        hrE.rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)
                      obtain ⟨erOut, hro, htr⟩ :=
                        hprem ΓL (dropZeroGScope ρ) eas er (hG.weaken hΓ) hxs' hr'
                      exact ⟨erOut, hro.of_weaken_dropZero hΓ, htr⟩
                · simp [h] at hprem
              · by_cases hconj : C.conjId?.map Subtype.val = some id
                · simp only [hconj, ↓reduceIte] at hprem ⊢
                  by_cases h : ar = [([], claimSort), ([], claimSort)]
                  · subst h
                    match args, hprem with
                    | .cons p (.cons q .nil), hprem =>
                        simp only [renameArgs, liftRen, ↓reduceDIte] at hprem ⊢
                        exact ⟨hconjW hΓ hprem.1, hconjW hΓ hprem.2⟩
                  · simp [h] at hprem
                · simp only [hconj, ↓reduceIte] at hprem ⊢
                  exact ProjExtClaims.extraClaim_of_weaken E eqs hΓ hprem

theorem dummySite_sound_conj (E : Spec.Env) (eqs : Spec.Equation → Prop)
    {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ) {t : FTerm Γ claimSort}
    (hprem : semClaimConj E eqs (weaken (t := exprSort) t)) :
    semClaimConj E eqs t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (ne_exprSort_of_val (by dsimp [mkProjSort]; decide)) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ =>
              rw [_ht] at hprem
              simp only [weaken, rename] at hprem
              rw [semClaimConj.eq_def] at hprem ⊢
              exact hprem
          | inl op =>
              rw [_ht] at hprem
              simp only [weaken, rename] at hprem
              rw [semClaimConj.eq_def] at hprem ⊢
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args (FSig T) ar Γ at args
              dsimp only at hprem ⊢
              by_cases hc : C.conjId?.map Subtype.val = some id
              · simp only [hc, ↓reduceIte] at hprem ⊢
                by_cases h : ar = [([], claimSort), ([], claimSort)]
                · subst h
                  match args, hprem with
                  | .cons p (.cons q .nil), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte] at hprem ⊢
                      exact ⟨dummySite_sound_conj E eqs hΓ hprem.1, dummySite_sound_conj E eqs hΓ hprem.2⟩
                · simp [h] at hprem
              · simp only [hc, ↓reduceIte] at hprem ⊢
                exact dummySite_sound_with (fun _ => False) (fun _ _ h => h) E eqs hΓ hprem
termination_by termSize t
decreasing_by
  · rw [_ht]; simp only [termSize, argsSize]; omega
  · rw [_ht]; simp only [termSize, argsSize]; omega

/-- Soundness of MM0 dummy-variable elimination (`MM0Site.dummySite`) on all claim heads. -/
theorem dummySite_sound (E : Spec.Env) (eqs : Spec.Equation → Prop) {Γ : Ctx (FSig T)} (hΓ : AllExpr Γ)
    {t : FTerm Γ claimSort}
    (hprem : semClaimTerm E eqs (weaken (t := exprSort) t)) :
    semClaimTerm E eqs t :=
  dummySite_sound_with (semClaimConj E eqs) (fun hΓ' => dummySite_sound_conj E eqs hΓ') E eqs hΓ hprem

end ClaimSemantics

section Section7
variable {T : Theory} [B : ProjExtBase T]

/-! ## Section 7: Generic `axiomRule?` Unpacking and Instantiation Lemmas for any `ProjExtBase` -/

abbrev axFrame {Γ : Ctx (mm0Sig T)}
    (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)) :
    Frame (mm0Sig T) :=
  ⟨Fin regEntries.length,
   fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩

abbrev axEnv0 (ax : TheoremDecl) {Γ : Ctx (mm0Sig T)}
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s)) :
    VarEnv (mm0Sig T) Γ := fun i =>
  if i < ax.arguments.length then bMap.lookup i
  else (ctxVars Γ)[i - ax.arguments.length]?

abbrev axRegMap (ax : TheoremDecl) {Γ : Ctx (mm0Sig T)}
    (bMap : List (Nat × Σ s : MM0Sort T, Var Γ s))
    (regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)) :
    RegMap T (axFrame regEntries) := fun j =>
  match regEntries.findFinIdx? (fun e => e.1 == j) with
  | none => none
  | some k =>
      some ⟨k, (regEntries.get k).2.1.map fun (v, pos) =>
        match bMap.find? (fun p => @sameVar (mm0Sig T) Γ _ _ p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos⟩

structure UnpackedAxiomRule (ax : TheoremDecl) (Γ : Ctx (mm0Sig T))
    (assign : BoundAssign T ax Γ) (hHead : MM0Head T)
    (rule : ContextualInference (mm0JudgeArity T)) where
  regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)
  regEntriesEq : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries
  frameEq : rule.frame = axFrame regEntries
  tConcl : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) (axFrame regEntries).arity) Γ hHead.val
  conclEq : rule.conclusion = ⟨hHead, Γ, .cons (frameEq ▸ tConcl) .nil⟩
  premsF : List (Judgment (mm0JudgeArity T) (axFrame regEntries))
  premsEq : rule.premises = frameEq ▸ premsF
  readsConcl : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      ax.conclusion hHead.val tConcl
  readsHyps : List.Forall₂
      (fun premJ h => ∃ t, premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧
        ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h premJ.head.val t)
      premsF ax.hypotheses

omit B in
theorem unpackAxiomRule {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ} {hHead : MM0Head T}
    {rule : ContextualInference (mm0JudgeArity T)}
    (hok : axiomRule? T ax Γ assign.bMap hHead = some rule) :
    Nonempty (UnpackedAxiomRule ax Γ assign hHead rule) := by
  obtain ⟨regEntries, hre, tC, premsF, rfl, hreadC, hhyps⟩ := axiomRule?_eq_some_inv hok
  dsimp only at hreadC hhyps
  refine ⟨⟨regEntries, hre, rfl, tC, rfl, premsF, rfl, ?_, ?_⟩⟩
  · exact hreadC
  · exact hhyps

private theorem argsToSub_inst_liftRule {F : Frame (mm0Sig T)}
    {Δ : Ctx (mm0Sig T)}
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity) :
    ∀ {bs : List (mm0Sig T).Srt}
      (vargs : Args (signature (mm0Sig T) F.arity) (bs.map fun s => ([], s)) Δ)
      {s' : (mm0Sig T).Srt} (v : Var bs s'),
      argsToSub (instantiateArgs σ (liftRuleArgs (B := B_world) vargs)) s' v =
        instantiate σ (liftRuleTerm (B := B_world) (argsToSub vargs s' v))
  | [], .nil, _, v => nomatch v
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: _, .cons _ tl, _, .succ v' => argsToSub_inst_liftRule σ tl v'

theorem inst_reads_rvar {F : Frame (mm0Sig T)} {regMap : RegMap T F}
    {Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Δ}
    {j : Nat} {s : MM0Sort T}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ s}
    (hread : ReadsTerm regMap env (.var j) s t)
    (hnone : env j = none)
    {k : F.Names} {depIdxs : List Nat} (hreg : regMap j = some ⟨k, depIdxs⟩)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity) :
    ∃ (hs : (F.arity k).2 = s) (r : Ren (FSig T) (F.arity k).1 Δ),
      instantiate σ (liftRuleTerm (B := B_world) t) = hs ▸ rename (S := FSig T) r (σ k) ∧
      ∀ (p : Nat) (s' : MM0Sort T) (v : Var (F.arity k).1 s'),
        (ctxVars (F.arity k).1)[p]? = some ⟨s', v⟩ →
        ∃ d, depIdxs[p]? = some d ∧ env d = some ⟨s', r s' v⟩ := by
  generalize he : Preterm.var j = e at hread
  cases hread with
  | bvar hv => cases he; rw [hnone] at hv; cases hv
  | term op _ _ _ =>
      have := (spine_eq_term_iff (.var j) op.id _).mpr he; simp [spine_var] at this
  | @rvar _ _ _ k' depIdxs' vargs _ hreg' hlook =>
      cases he
      have hkr := Option.some.inj (hreg'.symm.trans hreg); cases hkr
      obtain ⟨r, hsub, hidx⟩ := lookupVarArgs_to_ren hlook
      refine ⟨rfl, r, ?_, hidx⟩
      simp only [liftRuleTerm, instantiate]
      have hargSub : argsToSub (instantiateArgs σ (liftRuleArgs (B := B_world) vargs)) =
          fun s' v => Mettapedia.OSLF.Binding.Term.var (S := FSig T) (r s' v) := by
        funext s' v; rw [argsToSub_inst_liftRule σ vargs v, hsub s' v]; rfl
      rw [hargSub]; exact bind_of_ren (S := FSig T) r (σ k)

theorem inst_reads_bvar {F : Frame (mm0Sig T)} {regMap : RegMap T F}
    {Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Δ}
    {i : Nat} {s : MM0Sort T}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ s}
    (hread : ReadsTerm regMap env (.var i) s t)
    {s' : MM0Sort T} {v : Var Δ s'} (hv : env i = some ⟨s', v⟩)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity) :
    ∃ (hs : s' = s), instantiate σ (liftRuleTerm (B := B_world) t) = hs ▸ Mettapedia.OSLF.Binding.Term.var v := by
  generalize he : Preterm.var i = e at hread
  cases hread with
  | bvar hv' => cases he; have hEq := Option.some.inj (hv.symm.trans hv'); cases hEq; exact ⟨rfl, rfl⟩
  | rvar hnone _ _ => cases he; rw [hv] at hnone; cases hnone
  | term op _ _ _ =>
      have := (spine_eq_term_iff (.var i) op.id _).mpr he; simp [spine_var] at this

theorem inst_reads_term {F : Frame (mm0Sig T)} {regMap : RegMap T F}
    {Δ : Ctx (mm0Sig T)} {env : VarEnv (mm0Sig T) Δ}
    {tid : Nat} {args : List Preterm} {s : MM0Sort T}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig T) F.arity) Δ s}
    (hread : ReadsTerm regMap env (Preterm.applyArgs (.term tid) args) s t)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame (S_world T)).arity) :
    ∃ (op : MM0Op T s)
      (bargs : List (Nat × Nat × MM0Sort T))
      (rargs : List (Finset Nat × Preterm))
      (gargs : Args (signature (mm0Sig T) F.arity) op.arity Δ),
      op.id = tid ∧
      collectBoundArgs T 0 op.decl.arguments args = some bargs ∧
      collectRegularArgs op.decl op.decl.arguments args = some rargs ∧
      ReadsArgs regMap env op.decl bargs op.arity rargs gargs ∧
      instantiate σ (liftRuleTerm (B := B_world) t) =
        .op (.inl (.inl op)) (instantiateArgs σ (liftRuleArgs (B := B_world) gargs)) := by
  generalize he : Preterm.applyArgs (.term tid) args = e at hread
  cases hread with
  | bvar _ => have := (spine_eq_term_iff (.var _) tid args).mpr he.symm; simp [spine_var] at this
  | rvar _ _ _ => have := (spine_eq_term_iff (.var _) tid args).mpr he.symm; simp [spine_var] at this
  | term op hb hr hargs =>
      have hsp := (spine_applyArgs_term op.id _).symm.trans
        ((congrArg spine he.symm).trans (spine_applyArgs_term tid args))
      simp only [Prod.mk.injEq, Preterm.term.injEq] at hsp
      rcases hsp with ⟨hid, rfl⟩
      exact ⟨op, _, _, _, hid, hb, hr, hargs, rfl⟩

omit B in
theorem regEntries_mem_spec {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries) :
    regEntries.map Prod.fst = regularPositions ax.arguments ∧
    ∀ k : Fin regEntries.length,
      ∃ s deps, ax.arguments[(regEntries.get k).1]? = some (.regular s deps) ∧
        (regEntries.get k).2.2.val = s ∧
        (regEntries.get k).2.1 = allowedVarsIdx (S := mm0Sig T)
          ((boundPositions ax.arguments).filterMap fun u =>
            if u ∈ deps then none else assign.bMap.lookup u) := by
  suffices gen : ∀ (js : List Nat) (out : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)),
      js.mapM (axRegEntryFn T ax Γ assign.bMap) = some out →
      out.map Prod.fst = js ∧
      ∀ e ∈ out, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
        e.2.2.val = s ∧
        e.2.1 = allowedVarsIdx (S := mm0Sig T)
          ((boundPositions ax.arguments).filterMap fun u =>
            if u ∈ deps then none else assign.bMap.lookup u) by
    obtain ⟨hfst, hmem⟩ := gen (regularPositions ax.arguments) regEntries hre
    exact ⟨hfst, fun k => hmem (regEntries.get k) (List.get_mem regEntries k)⟩
  intro js
  induction js with
  | nil => intro out h; simp at h; subst h; exact ⟨rfl, fun _ h => by cases h⟩
  | cons j rest ih =>
      intro out h
      rw [List.mapM_cons] at h
      cases h1 : axRegEntryFn T ax Γ assign.bMap j with
      | none => simp [h1, Bind.bind, Option.bind] at h
      | some e =>
          simp only [h1, Bind.bind, Option.bind] at h
          cases h2 : rest.mapM (axRegEntryFn T ax Γ assign.bMap) with
          | none => simp [h2] at h
          | some outRest =>
              simp only [h2, Pure.pure, Option.some.injEq] at h
              subst h
              obtain ⟨hfst, hmem⟩ := ih outRest h2
              unfold axRegEntryFn at h1
              cases hb : ax.arguments[j]? with
              | none => simp [hb, Bind.bind, Option.bind] at h1
              | some b =>
                  simp only [hb, Bind.bind, Option.bind] at h1
                  cases b with
                  | bound _ => simp at h1
                  | regular s deps =>
                      cases hms : mkSort? T s with
                      | none => simp [hms] at h1
                      | some ms =>
                          simp only [hms, Pure.pure, Option.some.injEq] at h1
                          subst h1
                          refine ⟨congrArg (List.cons j) hfst, fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact ⟨s, deps, hb, mkSort?_eq_some hms, rfl⟩
                          · exact hmem x hx'

omit B in
theorem axEnv0_depIdx_eq {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {p : Nat} {s' : MM0Sort T}
    {w : Var Γ s'} {pos : Nat}
    (hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos)) :
    let allowed := (regEntries.get k).2.1
    let depIdxs := allowed.map fun (v, pos) =>
      match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
      | some (u, _) => u
      | none => ax.arguments.length + pos
    ∃ d, depIdxs[p]? = some d ∧ axEnv0 ax assign.bMap d = some ⟨s', w⟩ ∧
      (∀ u, assign.bMap.lookup u = some ⟨s', w⟩ → d = u) ∧
      (∀ u su vu, assign.bMap.lookup u = some ⟨su, vu⟩ → sameVar vu w = false → d ≠ u) := by
  obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
  obtain ⟨s, deps, _, _, hallowEq⟩ := hspec k
  have hpos : (ctxVars Γ)[pos]? = some ⟨s', w⟩ := by
    have hmem := List.mem_of_getElem? hget
    rw [hallowEq] at hmem
    exact List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp hmem).1
  dsimp only; rw [List.getElem?_map, hget]; dsimp only [Option.map_some]
  cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 w) with
  | none =>
      refine ⟨ax.arguments.length + pos, rfl, ?_, ?_, ?_⟩
      · simp only [axEnv0, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte, Nat.add_sub_cancel_left, hpos]
      · intro u hlk
        have hmem : (u, ⟨s', w⟩) ∈ assign.bMap := list_lookup_mem hlk
        exact False.elim (List.find?_eq_none.mp hfind (u, ⟨s', w⟩) hmem (sameVar_self w))
      · intro u su vu hlk _
        have hbd := assign.onlyBound u (by simp [hlk])
        have hlt : u < ax.arguments.length := by
          unfold boundPositions at hbd; exact List.mem_range.mp (List.mem_filter.mp hbd).1
        omega
  | some qu =>
      rcases qu with ⟨u, ⟨su, vu⟩⟩
      have hsame : sameVar vu w = true :=
        List.find?_some (p := fun q : Nat × (Σ s : MM0Sort T, Var Γ s) => sameVar q.2.2 w) hfind
      have hmemU : (u, ⟨su, vu⟩) ∈ assign.bMap := List.mem_of_find?_eq_some hfind
      have hlkU : assign.bMap.lookup u = some ⟨su, vu⟩ := by
        have hnd := assign.nodup
        generalize hbm : assign.bMap = bm at hmemU hnd ⊢
        clear hbm hfind hsame hpos hget hallowEq hspec hre
        induction bm with
        | nil => cases hmemU
        | cons hd tl ih =>
            rcases List.mem_cons.mp hmemU with rfl | htl
            · simp [List.lookup]
            · have hne : u ≠ hd.1 := fun heq =>
                (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(u, ⟨su, vu⟩), htl, heq⟩)
              simp only [List.lookup, beq_false_of_ne hne]
              exact ih htl (List.nodup_cons.mp hnd).2
      have hbdU : u ∈ boundPositions ax.arguments := assign.onlyBound u (by simp [hlkU])
      have hltU : u < ax.arguments.length := by
        unfold boundPositions at hbdU; exact List.mem_range.mp (List.mem_filter.mp hbdU).1
      obtain ⟨rfl, heqv⟩ := sameVar_eq hsame; cases heqv
      refine ⟨u, rfl, ?_, ?_, ?_⟩
      · simp only [axEnv0, hltU, ↓reduceIte]; exact hlkU
      · intro u' hlk'; exact (assign.inj u' u su su vu vu hlk' hlkU (sameVar_self vu)).symm
      · intro u' su' vu' hlk' hne heq; subst heq
        have := Option.some.inj (hlkU.symm.trans hlk'); cases this
        exact absurd (sameVar_self vu) (by rw [hne]; decide)

private theorem cast_ctxVars_get {S : Signature} {Γ : Ctx S}
    {L₁ L₂ : List ((Σ s : S.Srt, Var Γ s) × Nat)} (h : L₁ = L₂)
    {p : Nat} {s' : S.Srt} {v : Var (L₁.map fun q => q.1.1) s'}
    (hp : (ctxVars (L₁.map fun q => q.1.1))[p]? = some ⟨s', v⟩) :
    (ctxVars (L₂.map fun q => q.1.1))[p]? = some ⟨s', h ▸ v⟩ := by
  subst h; exact hp

theorem rvar_depth0_fresh {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {s : Nat} {deps : Finset Nat}
    (harg : ax.arguments[(regEntries.get k).1]? = some (.regular s deps))
    {r₀ : Ren (FSig T) ((axFrame regEntries).arity k).1 Γ}
    (hr₀ : ∀ (p : Nat) (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u, _) => u
          | none => ax.arguments.length + pos)[p]? = some d ∧
        axEnv0 ax assign.bMap d = some ⟨s', r₀ s' v⟩)
    {u : Nat} (huBound : u ∈ boundPositions ax.arguments) (hnot : u ∉ deps)
    {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig T) x (rename (S := FSig T) r₀ t) := by
  obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
  obtain ⟨s0, deps0, harg0, _, hallowEq⟩ := hspec k
  have hsd := Option.some.inj (harg0.symm.trans harg); cases hsd
  refine not_freeIn_rename_of_avoid (S := FSig T) r₀ x t fun s' v => ?_
  obtain ⟨p, hp⟩ := ctxVars_var_pos v
  have hcv := cast_ctxVars_get (S := mm0Sig T) hallowEq hp
  obtain ⟨w, pos, hgetA, _, hforb⟩ := allowedVarsIdx_getElem _ hcv
  have hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos) := by rw [hallowEq]; exact hgetA
  obtain ⟨d1, hd1, henv1, _, _⟩ := axEnv0_depIdx_eq hre hget
  obtain ⟨d2, hd2, henv2⟩ := hr₀ p s' v hp
  have hdEq : d1 = d2 := Option.some.inj (hd1.symm.trans hd2); subst hdEq
  have hwEq := Option.some.inj (henv1.symm.trans henv2)
  have hwr0 : w = r₀ s' v := eq_of_heq (Sigma.mk.inj_iff.mp hwEq).2
  rw [← hwr0]
  exact (sameVar_fsig_eq x w).trans
    (hforb ⟨exprSort, x⟩ (List.mem_filterMap.mpr ⟨u, huBound, by simp only [hnot, ↓reduceIte]; exact hx⟩))

theorem rvar_depth1_props {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {s : Nat} {deps : Finset Nat}
    (harg : ax.arguments[(regEntries.get k).1]? = some (.regular s deps))
    {u : Nat} {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    {r₀ : Ren (FSig T) ((axFrame regEntries).arity k).1 Γ}
    {r₁ : Ren (FSig T) ((axFrame regEntries).arity k).1 (exprSort :: Γ)}
    (hr₀ : ∀ (p : Nat) (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        axEnv0 ax assign.bMap d = some ⟨s', r₀ s' v⟩)
    (hr₁ : ∀ (p : Nat) (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u exprSort (axEnv0 ax assign.bMap) d = some ⟨s', r₁ s' v⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig T) (.succ x) (rename (S := FSig T) r₁ t) ∧
    rename (S := FSig T) (openAt x) (rename (S := FSig T) r₁ t) = rename (S := FSig T) r₀ t ∧
    (u ∉ deps → u ∈ boundPositions ax.arguments → rename (S := FSig T) r₁ t = weaken (t := exprSort) (rename (S := FSig T) r₀ t)) ∧
    (∀ u' y, u' ≠ u → u' ∈ boundPositions ax.arguments → u' ∉ deps →
      assign.bMap.lookup u' = some ⟨exprSort, y⟩ → ¬ FreeIn (S := FSig T) (.succ y) (rename (S := FSig T) r₁ t)) := by
  have hslot : ∀ (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (s' = exprSort ∧ HEq (r₀ s' v) x ∧ HEq (r₁ s' v) (Var.zero : Var (exprSort :: Γ) exprSort)) ∨
      (sameVar x (r₀ s' v) = false ∧ r₁ s' v = .succ (r₀ s' v)) := by
    intro s' v
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨_, deps0, _, _, hallowEq⟩ := hspec k
    have hcv := cast_ctxVars_get (S := mm0Sig T) hallowEq hp
    obtain ⟨w, pos, hgetA, _, _⟩ := allowedVarsIdx_getElem _ hcv
    have hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos) := by rw [hallowEq]; exact hgetA
    obtain ⟨d, hd, henv0, hdu, _⟩ := axEnv0_depIdx_eq hre hget
    obtain ⟨d0, hd0, h0⟩ := hr₀ p s' v hp
    obtain ⟨d1, hd1, h1⟩ := hr₁ p s' v hp
    have hd0Eq : d = d0 := Option.some.inj (hd.symm.trans hd0)
    have hd1Eq : d = d1 := Option.some.inj (hd.symm.trans hd1)
    subst hd0Eq; subst hd1Eq
    have hwEq := Option.some.inj (henv0.symm.trans h0)
    have hwr0 : w = r₀ s' v := eq_of_heq (Sigma.mk.inj_iff.mp hwEq).2
    by_cases hduEq : d = u
    · subst hduEq
      simp only [VarEnv.cons, ↓reduceIte, Option.some.injEq] at h1
      rcases Sigma.mk.inj_iff.mp h1 with ⟨hs', h1v⟩; subst hs'
      have hbdU : d ∈ boundPositions ax.arguments := assign.onlyBound d (by simp [hx])
      have hltU : d < ax.arguments.length := by
        unfold boundPositions at hbdU; exact List.mem_range.mp (List.mem_filter.mp hbdU).1
      simp only [axEnv0, hltU, ↓reduceIte] at henv0
      have hwx : w = x := eq_of_heq (Sigma.mk.inj_iff.mp (Option.some.inj (henv0.symm.trans hx))).2
      exact .inl ⟨rfl, by rw [← hwr0, hwx]; rfl, h1v.symm⟩
    · simp only [VarEnv.cons, hduEq, ↓reduceIte, henv0, Option.map_some, Option.some.injEq] at h1
      have h1eq : Var.succ w = r₁ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
      have hne : sameVar x w = false := by
        cases hsv : sameVar x w with
        | false => rfl
        | true => obtain ⟨rfl, heqw⟩ := sameVar_eq hsv; cases heqw; exact False.elim (hduEq (hdu u hx))
      exact .inr ⟨hwr0 ▸ hne, hwr0 ▸ h1eq.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine not_freeIn_rename_of_avoid (S := FSig T) r₁ (.succ x) t fun s' v => ?_
    rcases hslot s' v with ⟨rfl, _, h1⟩ | ⟨hne, h1⟩
    · rw [eq_of_heq h1]; rfl
    · rw [h1]; exact (sameVar_fsig_eq x (r₀ s' v)).trans hne
  · refine (rename_comp (S := FSig T) r₁ (openAt x) t).trans ?_
    congr 1; funext s' v
    rcases hslot s' v with ⟨rfl, h0, h1⟩ | ⟨_, h1⟩
    · rw [eq_of_heq h0, eq_of_heq h1]; rfl
    · rw [h1]; rfl
  · intro hnot huBd
    have hnoX := rvar_depth0_fresh hre harg hr₀ huBd hnot hx t
    refine (rename_congr_freeIn (S := FSig T) t (r₂ := fun s' v => .succ (r₀ s' v)) fun s' v hv => ?_).trans
      (rename_comp (S := FSig T) r₀ (fun _ v => .succ v) t).symm
    rcases hslot s' v with ⟨rfl, h0, _⟩ | ⟨_, h1⟩
    · have hr0eq := eq_of_heq h0
      exact False.elim (hnoX ((freeIn_rename_iff (S := FSig T) r₀ x t).mpr
        ⟨exprSort, v, hv, by rw [hr0eq]; exact (sameVar_fsig_eq x x).trans (sameVar_self x)⟩))
    · exact h1
  · intro u' y _ hu'Bd hnot' hy
    have hnoY := rvar_depth0_fresh hre harg hr₀ hu'Bd hnot' hy t
    intro hfree
    obtain ⟨s', v, hv, hsame⟩ := (freeIn_rename_iff (S := FSig T) r₁ (.succ y) t).mp hfree
    rcases hslot s' v with ⟨rfl, _, h1⟩ | ⟨_, h1⟩
    · rw [eq_of_heq h1] at hsame; simp [sameVar] at hsame
    · rw [h1] at hsame; exact hnoY ((freeIn_rename_iff (S := FSig T) r₀ y t).mpr ⟨s', v, hv, hsame⟩)

theorem rvar_depth2_props {ax : TheoremDecl} {Γ : Ctx (mm0Sig T)}
    {assign : BoundAssign T ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort T, Var Γ s) × Nat) × MM0Sort T)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn T ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {u₁ u₂ : Nat} (hneU : u₁ ≠ u₂)
    {y : Var Γ exprSort} (hy : assign.bMap.lookup u₂ = some ⟨exprSort, y⟩)
    {r₁ : Ren (FSig T) ((axFrame regEntries).arity k).1 (exprSort :: Γ)}
    {r₂ : Ren (FSig T) ((axFrame regEntries).arity k).1 (exprSort :: exprSort :: Γ)}
    (hr₁ : ∀ (p : Nat) (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap) d = some ⟨s', r₁ s' v⟩)
    (hr₂ : ∀ (p : Nat) (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u₂ exprSort (VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap)) d = some ⟨s', r₂ s' v⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig T) (.succ (.succ y)) (rename (S := FSig T) r₂ t) ∧
    rename (S := FSig T) (openAtInner y) (rename (S := FSig T) r₂ t) = rename (S := FSig T) r₁ t := by
  have hslot : ∀ (s' : MM0Sort T) (v : Var ((axFrame regEntries).arity k).1 s'),
      (s' = exprSort ∧ HEq (r₂ s' v) (Var.zero : Var (exprSort :: exprSort :: Γ) exprSort) ∧
        HEq (r₁ s' v) (Var.succ y : Var (exprSort :: Γ) exprSort)) ∨
      (s' = exprSort ∧ HEq (r₂ s' v) (Var.succ Var.zero : Var (exprSort :: exprSort :: Γ) exprSort) ∧
        HEq (r₁ s' v) (Var.zero : Var (exprSort :: Γ) exprSort)) ∨
      (∃ w : Var Γ s', sameVar y w = false ∧ r₂ s' v = .succ (.succ w) ∧ r₁ s' v = .succ w) := by
    intro s' v
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨_, deps0, _, _, hallowEq⟩ := hspec k
    have hcv := cast_ctxVars_get (S := mm0Sig T) hallowEq hp
    obtain ⟨w, pos, hgetA, _, _⟩ := allowedVarsIdx_getElem _ hcv
    have hget : (regEntries.get k).2.1[p]? = some (⟨s', w⟩, pos) := by rw [hallowEq]; exact hgetA
    obtain ⟨d, hd, henv0, hdu, _⟩ := axEnv0_depIdx_eq hre hget
    obtain ⟨d1, hd1, h1⟩ := hr₁ p s' v hp
    obtain ⟨d2, hd2, h2⟩ := hr₂ p s' v hp
    have hd1Eq : d = d1 := Option.some.inj (hd.symm.trans hd1)
    have hd2Eq : d = d2 := Option.some.inj (hd.symm.trans hd2)
    subst hd1Eq; subst hd2Eq
    by_cases hdu2 : d = u₂
    · subst hdu2
      simp only [VarEnv.cons, ↓reduceIte, Option.some.injEq] at h2
      rcases Sigma.mk.inj_iff.mp h2 with ⟨hs', h2v⟩; subst hs'
      have hne21 : d ≠ u₁ := hneU.symm
      have hbd2 : d ∈ boundPositions ax.arguments := assign.onlyBound d (by simp [hy])
      have hlt2 : d < ax.arguments.length := by
        unfold boundPositions at hbd2; exact List.mem_range.mp (List.mem_filter.mp hbd2).1
      simp only [VarEnv.cons, hne21, ↓reduceIte, axEnv0, hlt2] at h1
      have h1' : Option.map
          (fun x : Σ s : MM0Sort T, Var Γ s =>
            (⟨x.fst, x.snd.succ⟩ : Σ s : MM0Sort T, Var (exprSort :: Γ) s))
          (some (⟨exprSort, y⟩ : Σ s : MM0Sort T, Var Γ s)) =
          some ⟨exprSort, r₁ exprSort v⟩ := by rw [← hy]; exact h1
      exact .inl ⟨rfl, h2v.symm, (Sigma.mk.inj_iff.mp (Option.some.inj h1')).2.symm⟩
    · by_cases hdu1 : d = u₁
      · subst hdu1
        simp only [VarEnv.cons, hdu2, ↓reduceIte, Option.map_some, Option.some.injEq] at h1 h2
        rcases Sigma.mk.inj_iff.mp h1 with ⟨hs', h1v⟩; subst hs'
        exact .inr (.inl ⟨rfl, (Sigma.mk.inj_iff.mp h2).2.symm, h1v.symm⟩)
      · simp only [VarEnv.cons, hdu2, hdu1, ↓reduceIte, henv0, Option.map_some, Option.some.injEq] at h1 h2
        have h1eq : Var.succ w = r₁ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        have h2eq : Var.succ (Var.succ w) = r₂ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        have hneY : sameVar y w = false := by
          cases hsv : sameVar y w with
          | false => rfl
          | true => obtain ⟨rfl, heqw⟩ := sameVar_eq hsv; cases heqw; exact False.elim (hdu2 (hdu u₂ hy))
        exact .inr (.inr ⟨w, hneY, h2eq.symm, h1eq.symm⟩)
  constructor
  · refine not_freeIn_rename_of_avoid (S := FSig T) r₂ (.succ (.succ y)) t fun s' v => ?_
    rcases hslot s' v with ⟨rfl, h2, _⟩ | ⟨rfl, h2, _⟩ | ⟨w, hneY, h2, _⟩
    · rw [eq_of_heq h2]; rfl
    · rw [eq_of_heq h2]; rfl
    · rw [h2]; exact (sameVar_fsig_eq y w).trans hneY
  · refine (rename_comp (S := FSig T) r₂ (openAtInner y) t).trans ?_
    congr 1; funext s' v
    rcases hslot s' v with ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨w, _, h2, h1⟩
    · rw [eq_of_heq h2, eq_of_heq h1]; rfl
    · rw [eq_of_heq h2, eq_of_heq h1]; rfl
    · rw [h2, h1]; rfl

end Section7

/-! ## Section 8: Global `proj.mm0` (`leanProjTheory`) Extension Instances -/

instance projBase_extBase : ProjExtBase leanProjTheory where
  sort_ext _ _ := rfl
  term_ext _ _ := rfl
  thm_ext _ _ := rfl
  strict_only_expr := leanProj_sort_profile.1
  provable_only_claim := leanProj_sort_profile.2.1

instance projBase_extExpr : ProjExtExpr leanProjTheory where
  evalExtra := fun _ _ _ => False
  extra_id_ge := fun h => h.elim
  extra_unique := fun h => h.elim
  extra_rename := by intro _ _ _ _ _ _ _ h; exact h.elim
  extra_of_rename := by intro _ _ _ _ _ _ _ h; exact h.elim
  extra_bind := by intro _ _ _ _ _ _ _ h; exact h.elim
  extra_liftN := fun _ h => h.elim
  extra_inst := fun _ _ h => h.elim
  extra_no_loose := fun _ h => h.elim

instance projBase_extClaims : ProjExtClaims leanProjTheory where
  semExtraClaim := fun _ _ {_} _ _ => False
  extraClaim_of_weaken := by intro _ _ _ _ _ _ h; exact h

end Mettapedia.Languages.MM0.LeanLogic.LeanProjSemantics
