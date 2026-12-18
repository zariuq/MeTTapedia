module

public import Mettapedia.GSLT.Core.InferenceColimits
public import Mettapedia.Languages.MM0.GSLTQuotient
public import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public import Mettapedia.Languages.MM0.LeanLogic.ApartEncoding

/-!
# Semantic Model of `G_LeanAlpha` (`core.mm0 + alpha.mm0` as GSLT) into `Lean4Lean`

Defines the Lean-side semantic interpretation of every sort and all 20 claim heads of the
byte-certified `SpecTables.leanAlphaTheory` presentation `G_LeanAlpha hypsJ`:

1. **Explicit `AllExpr` invariant**: `AllExpr Γ := ∀ s ∈ Γ, s = exprSort` is proved closed
   backwards under every rule of `G_LeanAlpha hypsJ` (`g_leanAlpha_rule_preserves_allExpr`),
   yielding the restricted `InferenceTheory` `exprG_LeanAlphaTheory hypsJ` with
   `exprG_LeanAlphaTheory_holds_iff` (zero vacuous judgments in `semClaim`).
2. **Ground sort denotations** (`denNum`, `denWord`, `SemName`/`denName`, `denLevel`,
   `denLevels`, `denMask`, invariant under `bind`/`rename` when `AllExpr Γ`) and
   **native-binder expression/scope semantics** (`EvalExpr`, `ReadsScope`, `subst0`, `FreeIn`,
   `openAt`, `openAtInner`), with `EvalExpr.unique`, `EvalExpr.rename_scope`,
   `EvalExpr.of_rename_scope`, `EvalExpr.liftN`, `EvalExpr.subst0_sound`, and
   `rename_inj_freeIn`.
3. **All 20 MM0 claim heads** (`semClaimTerm` / `semClaim`), interpreting `alpha` as native
   `FTerm` equality, `subst` as native `subst0`, `eq` as `Lean4Lean.VEnv.IsDefEq` under every
   valid `ReadsScope`, and all auxiliary heads (`atBit`..`lookup`, `has`, `equation`) as exact
   Lean-side propositions, plus `dummySite_sound`.
4. **Table-generated axiom obligations (`AxiomSoundAt`)** directly against
   `SpecTables.leanAlphaTheory.theoremSignature` (zero restated axioms), together with the
   generic `axiomRule?` unpacking and instantiation lemmas (`UnpackedAxiomRule`,
   `inst_reads_bvar`, `inst_reads_rvar`, `inst_reads_term`, and depth-0/1/2 freshness and
   opening theorems `rvar_depth0_fresh`, `rvar_depth1_props`, `rvar_depth2_props`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics

open Lean4Lean Kernel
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
open Mettapedia.Languages.MM0.LeanLogic.ApartEncoding

/-! ## Section 1: Ambient World Presentation and Explicit `AllExpr` Invariant -/

def claimSort : MM0Sort leanAlphaTheory := ⟨claimSortIdx, by decide⟩
def numSort : MM0Sort leanAlphaTheory := ⟨numSortIdx, by decide⟩
def nameSort : MM0Sort leanAlphaTheory := ⟨nameSortIdx, by decide⟩
def wordSort : MM0Sort leanAlphaTheory := ⟨wordSortIdx, by decide⟩
def levelSort : MM0Sort leanAlphaTheory := ⟨levelSortIdx, by decide⟩
def levelsSort : MM0Sort leanAlphaTheory := ⟨levelsSortIdx, by decide⟩
def maskSort : MM0Sort leanAlphaTheory := ⟨maskSortIdx, by decide⟩
def worldSort : MM0Sort leanAlphaTheory := ⟨worldSortIdx, by decide⟩
def scopeSort : MM0Sort leanAlphaTheory := ⟨scopeSortIdx, by decide⟩
def exprSort : MM0Sort leanAlphaTheory := ⟨exprSortIdx, by decide⟩

def claimHead : MM0Head leanAlphaTheory :=
  ⟨claimSort, ⟨{ strict := true, provable := true }, by decide, rfl⟩⟩

/-- Ambient frame carrying the single ground world constant `E : world` (definitionally equal
to `LeanToMM0TMap.B_world`). -/
def B_world : Frame (mm0Sig leanAlphaTheory) :=
  ⟨Unit, fun () => ([], worldSort)⟩

/-- Signature `mm0Sig leanAlphaTheory` extended with frozen `E : world`. -/
abbrev S_world : Signature :=
  signature (mm0Sig leanAlphaTheory) B_world.arity

/-- Frozen ambient signature with `emptyFrame S_world` (structured with `Srt := MM0Sort leanAlphaTheory`
so `Ctx FSig` is reducibly `List (MM0Sort leanAlphaTheory)` while definitionally equal to
`signature S_world (emptyFrame S_world).arity`). -/
abbrev FSig : Signature :=
  { Srt := MM0Sort leanAlphaTheory
    Op := (signature S_world (emptyFrame S_world).arity).Op
    arity := (signature S_world (emptyFrame S_world).arity).arity }

theorem sameVar_fsig_eq {Γ : Ctx FSig} {s₁ s₂ : MM0Sort leanAlphaTheory}
    (v₁ : Var Γ s₁) (v₂ : Var Γ s₂) :
    @sameVar FSig Γ s₁ s₂ v₁ v₂ = @sameVar (mm0Sig leanAlphaTheory) Γ s₁ s₂ v₁ v₂ := by
  induction v₁ with
  | zero => cases v₂ <;> rfl
  | succ w ih => cases v₂ with | zero => rfl | succ w' => exact ih w'

/-- Native-binder GSLT presentation of `core.mm0 + alpha.mm0` with world hypotheses `hypsJ`. -/
abbrev G_LeanAlpha (hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)) :
    Presentation (S := S_world) (mm0JudgeArity leanAlphaTheory) :=
  withHypotheses (mm0Presentation leanAlphaTheory) B_world hypsJ

/-- Native-binder GSLT term in `S_world` under ambient frame `B_world`. -/
abbrev GTerm (Γ : Ctx (mm0Sig leanAlphaTheory)) (s : MM0Sort leanAlphaTheory) : Type :=
  Mettapedia.OSLF.Binding.Term S_world Γ s

/-- Frozen native-binder GSLT term over `emptyFrame S_world`. -/
abbrev FTerm (Γ : Ctx FSig) (s : MM0Sort leanAlphaTheory) : Type :=
  Mettapedia.OSLF.Binding.Term FSig Γ s

/-- Frozen judgment of `G_LeanAlpha` at `emptyFrame S_world`. -/
abbrev FJudgment : Type :=
  Judgment (S := S_world) (mm0JudgeArity leanAlphaTheory) (emptyFrame S_world)

/-- Every ambient object variable in `Γ` has sort `exprSort` (the unique non-strict sort of
`core.mm0 + alpha.mm0`). -/
def AllExpr (Γ : Ctx FSig) : Prop :=
  ∀ s ∈ Γ, s = exprSort

theorem allExpr_nil : AllExpr [] := fun _ h => by cases h

theorem allExpr_cons {Γ : Ctx FSig} (h : AllExpr Γ) :
    AllExpr (exprSort :: Γ) := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | hs'
  · rfl
  · exact h s hs'

theorem allExpr_append {Δ Γ : Ctx FSig}
    (hΔ : AllExpr Δ) (hΓ : AllExpr Γ) : AllExpr (Δ ++ Γ) := by
  intro s hs
  rcases List.mem_append.mp hs with h1 | h2
  · exact hΔ s h1
  · exact hΓ s h2

theorem allExpr_replicate (k : Nat) : AllExpr (List.replicate k exprSort) := by
  intro s hs
  exact (List.mem_replicate.mp hs).2

theorem allExpr_var_sort {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {s : MM0Sort leanAlphaTheory} (v : Var Γ s) : s = exprSort := by
  induction v with
  | zero => exact hΓ _ List.mem_cons_self
  | succ w ih => exact ih (fun s' hs' => hΓ s' (List.mem_cons_of_mem _ hs'))

theorem no_var_of_ne_expr {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {s : MM0Sort leanAlphaTheory} (hne : s ≠ exprSort) (v : Var Γ s) : False :=
  hne (allExpr_var_sort hΓ v)

theorem leanAlpha_sort_profile :
    (∀ p ∈ leanAlphaTheory.sorts, p.2.strict = false → p.1 = exprSortIdx) ∧
    (∀ p ∈ leanAlphaTheory.sorts, p.2.provable = true → p.1 = claimSortIdx) ∧
    (∀ p ∈ leanAlphaTheory.theorems, p.1 < 82) ∧
    ((List.range 82).all (fun i => (leanAlphaTheory.theoremSignature i).isSome) = true) := by
  decide +kernel

theorem dummyAllowed_eq_exprSort {s : MM0Sort leanAlphaTheory}
    (h : DummyAllowed leanAlphaTheory s) : s = exprSort := by
  obtain ⟨info, hfound, hns, _⟩ := h
  have hmem : (s.val, info) ∈ leanAlphaTheory.sorts := by
    unfold Theory.sortSignature at hfound
    exact list_lookup_mem hfound
  exact Subtype.ext (leanAlpha_sort_profile.1 _ hmem hns)

theorem mm0Head_eq_claimHead (h : MM0Head leanAlphaTheory) : h = claimHead := by
  obtain ⟨s, info, hfound, hprov⟩ := h
  have hmem : (s.val, info) ∈ leanAlphaTheory.sorts := by
    unfold Theory.sortSignature at hfound
    exact list_lookup_mem hfound
  exact Subtype.ext (Subtype.ext (leanAlpha_sort_profile.2.1 _ hmem hprov))

theorem leanAlphaTheory_thm_lt {id : Nat} {ax : TheoremDecl}
    (hfound : leanAlphaTheory.theoremSignature id = some ax) : id < 82 := by
  have hmem : (id, ax) ∈ leanAlphaTheory.theorems := by
    unfold Theory.theoremSignature at hfound
    exact list_lookup_mem hfound
  exact leanAlpha_sort_profile.2.2.1 _ hmem

theorem leanAlphaTheory_thm_isSome (id : Fin 82) :
    (leanAlphaTheory.theoremSignature id.val).isSome = true :=
  List.all_eq_true.mp leanAlpha_sort_profile.2.2.2 id.val (List.mem_range.mpr id.isLt)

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

/-- **Explicit `AllExpr` backward-preservation invariant**: for every site and assignment of
`G_LeanAlpha hypsJ`, if the instantiated conclusion lives in an `AllExpr` context, then every
instantiated premise also lives in an `AllExpr` context. -/
theorem g_leanAlpha_rule_preserves_allExpr
    (hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world))
    (site : (G_LeanAlpha hypsJ).Site)
    (σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity (emptyFrame S_world).arity)
    (hconcl : AllExpr (((G_LeanAlpha hypsJ).rule site).conclusion.instantiate σ).context) :
    ∀ p ∈ ((G_LeanAlpha hypsJ).rule site).premises,
      AllExpr (p.instantiate σ).context := by
  cases site with
  | inr _ =>
      intro p hp
      cases hp
  | inl msite =>
      cases msite with
      | axiomSite id ax found Γ assign hHead ok =>
          intro p hp
          have hruleEq : axiomRule? leanAlphaTheory ax Γ assign.bMap hHead =
              some ((axiomRule? leanAlphaTheory ax Γ assign.bMap hHead).get ok) :=
            (Option.some_get ok).symm
          obtain ⟨hcc, hpc⟩ := axiomRule?_contexts hruleEq
          obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp
          have hctxP : (liftRuleJudgment (B := B_world) p₀ |>.instantiate σ).context = Γ := hpc p₀ hp₀
          have hctxC : (((G_LeanAlpha hypsJ).rule (.inl (.axiomSite id ax found Γ assign hHead ok))).conclusion.instantiate σ).context = Γ := hcc
          rw [hctxP]
          rwa [hctxC] at hconcl
      | dummySite Γ s allowed hHead =>
          intro p hp
          have hs : s = exprSort := dummyAllowed_eq_exprSort allowed
          have hpEq : p = liftRuleJudgment (B := B_world)
              ⟨hHead, s :: Γ, .cons (weaken (generator (S := mm0Sig leanAlphaTheory) (fun () => (Γ, hHead.val)) ())) .nil⟩ :=
            List.mem_singleton.mp hp
          subst hpEq
          have hctxC : (((G_LeanAlpha hypsJ).rule (.inl (.dummySite Γ s allowed hHead))).conclusion.instantiate σ).context = Γ := rfl
          rw [hctxC] at hconcl
          change AllExpr (s :: Γ)
          rw [hs]
          exact allExpr_cons hconcl

/-- **`AllExpr`-restricted `InferenceTheory` of `G_LeanAlpha hypsJ`**: its judgments are pairs
`⟨j, hΓ⟩` where `AllExpr j.context` holds explicitly (no vacuous judgments). -/
def exprG_LeanAlphaTheory
    (hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world)) :
    InferenceTheory.{0} where
  Judgment := { j : FJudgment // AllExpr j.context }
  rule concl prems :=
    ∃ (site : (G_LeanAlpha hypsJ).Site)
      (σ : OSLF.Binding.ContextualFamily.Assignment ((G_LeanAlpha hypsJ).rule site).frame.arity (emptyFrame S_world).arity),
      ((G_LeanAlpha hypsJ).rule site).conclusion.instantiate σ = concl.val ∧
      ((G_LeanAlpha hypsJ).rule site).premises.map (·.instantiate σ) = prems.map Subtype.val

/-- Exact equivalence between `G_LeanAlpha.Holds` on an `AllExpr` judgment and
`(exprG_LeanAlphaTheory hypsJ).Holds`. -/
theorem exprG_LeanAlphaTheory_holds_iff
    (hypsJ : List (Judgment (mm0JudgeArity leanAlphaTheory) B_world))
    (j : FJudgment) (hΓ : AllExpr j.context) :
    (exprG_LeanAlphaTheory hypsJ).Holds ⟨j, hΓ⟩ ↔
      (G_LeanAlpha hypsJ).Holds (B := emptyFrame S_world) j := by
  constructor
  · intro h
    refine InferenceTheory.Derives.rec (S := exprG_LeanAlphaTheory hypsJ)
      (motive := fun x _ => (G_LeanAlpha hypsJ).Holds (B := emptyFrame S_world) x.val)
      (fun hf => False.elim hf) ?_ h
    intro x ps hr _ ih
    obtain ⟨site, σ, hconcl, hprems⟩ := hr
    rw [← hconcl]
    refine Presentation.Holds.rule site σ fun prem hmem => ?_
    have hmem' : prem.instantiate σ ∈ ps.map Subtype.val := by
      rw [← hprems]
      exact List.mem_map_of_mem hmem
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hmem'
    exact hqEq ▸ ih q hq
  · intro h
    induction h with
    | rule site σ _ ih =>
        have hpremsAll := g_leanAlpha_rule_preserves_allExpr hypsJ site σ hΓ
        let ps : List { j : FJudgment // AllExpr j.context } :=
          ((G_LeanAlpha hypsJ).rule site).premises.attach.map fun ⟨p, hp⟩ =>
            ⟨p.instantiate σ, hpremsAll p hp⟩
        have hpsMap : ((G_LeanAlpha hypsJ).rule site).premises.map (·.instantiate σ) =
            ps.map Subtype.val := by
          simp [ps, List.map_map, Function.comp_def]
        refine InferenceTheory.Derives.infer (ps := ps) ⟨site, σ, rfl, hpsMap⟩ ?_
        intro q hq
        obtain ⟨⟨p, hp⟩, _, rfl⟩ := List.mem_map.mp hq
        exact ih p hp (hpremsAll p hp)

/-! ## Section 2: Total Ground Denotations -/

/-- Free 3-constructor algebra for `name` terms (total on arbitrary terms, avoiding UTF-8 decoding). -/
inductive SemName where
  | anon
  | str (p : SemName) (w : Nat)
  | num (p : SemName) (w : Nat)
  deriving DecidableEq

/-- Canonical embedding of `Lean.Name` into `SemName` matching `Encoding.encodeName`. -/
def SemName.embed : Lean.Name → SemName
  | .anonymous => .anon
  | .str p s => .str (SemName.embed p) (textCode s)
  | .num p k => .num (SemName.embed p) k

theorem SemName.embed_injective : Function.Injective SemName.embed := by
  intro a
  induction a with
  | anonymous => intro b h; cases b <;> first | rfl | cases h
  | str p s ih =>
      intro b h; cases b with
      | str p' s' =>
          have h1 := SemName.str.inj h
          exact congrArg₂ Lean.Name.str (ih h1.1) (Binding.textCode_injective h1.2)
      | _ => cases h
  | num p k ih =>
      intro b h; cases b with
      | num p' k' =>
          have h1 := SemName.num.inj h
          exact congrArg₂ Lean.Name.num (ih h1.1) h1.2
      | _ => cases h

private theorem bindArgs_cast {S : Signature} {Γ Δ : Ctx S} (σ : Sub S Γ Δ)
    {as₁ as₂ : List (MetaArity S)} (h : as₁ = as₂) (args : Args S as₁ Γ) :
    h ▸ OSLF.Binding.bindArgs σ args = OSLF.Binding.bindArgs σ (h ▸ args) := by
  subst h; rfl

private theorem renameArgs_cast {S : Signature} {Γ Δ : Ctx S} (r : Ren S Γ Δ)
    {as₁ as₂ : List (MetaArity S)} (h : as₁ = as₂) (args : Args S as₁ Γ) :
    h ▸ renameArgs r args = renameArgs r (h ▸ args) := by
  subst h; rfl

mutual
def termSize {S : Signature} : {Γ : Ctx S} → {s : S.Srt} →
    Mettapedia.OSLF.Binding.Term S Γ s → Nat
  | _, _, .var _ => 1
  | _, _, .op _ args => argsSize args + 1

def argsSize {S : Signature} : {as : List (MetaArity S)} → {Γ : Ctx S} →
    Args S as Γ → Nat
  | _, _, .nil => 0
  | _, _, .cons h t => termSize h + argsSize t + 1
end

theorem argsSize_cast {S : Signature} {Γ : Ctx S}
    {as₁ as₂ : List (MetaArity S)} (h : as₁ = as₂) (args : Args S as₁ Γ) :
    argsSize (h ▸ args) = argsSize args := by
  subst h; rfl

theorem termSize_cons1 {S : Signature} {Γ : Ctx S} {s₁ : S.Srt}
    {as : List (MetaArity S)} (h : as = [([], s₁)]) (args : Args S as Γ)
    {a : Mettapedia.OSLF.Binding.Term S ([] ++ Γ) s₁}
    (hargs : h ▸ args = Args.cons a Args.nil) :
    termSize a < argsSize args + 1 := by
  subst h; cases hargs; simp only [argsSize]; omega

theorem termSize_cons2 {S : Signature} {Γ : Ctx S} {s₁ s₂ : S.Srt}
    {as : List (MetaArity S)} (h : as = [([], s₁), ([], s₂)]) (args : Args S as Γ)
    {a : Mettapedia.OSLF.Binding.Term S ([] ++ Γ) s₁}
    {b : Mettapedia.OSLF.Binding.Term S ([] ++ Γ) s₂}
    (hargs : h ▸ args = Args.cons a (Args.cons b Args.nil)) :
    termSize a < argsSize args + 1 ∧ termSize b < argsSize args + 1 := by
  subst h; cases hargs; simp only [argsSize]; omega

/-- Total ground decoder for `num` terms (`0 = zero`, `1 = next`). -/
def denNum {Γ : Ctx FSig} : FTerm Γ numSort → Nat
  | .var _ => 0
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

/-- Total ground decoder for `word` terms (`2 = endBits`, `3 = bitZero`, `4 = bitOne`). -/
def denWord {Γ : Ctx FSig} : FTerm Γ wordSort → Nat
  | .var _ => 0
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

/-- Total ground decoder for `name` terms (`5 = anon`, `6 = strName`, `7 = numName`). -/
def denName {Γ : Ctx FSig} : FTerm Γ nameSort → SemName
  | .var _ => .anon
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

/-- Total ground decoder for `level` terms (`8..12`: `base`, `param`, `succ`, `join`, `imax`). -/
def denLevel {Γ : Ctx FSig} : FTerm Γ levelSort → VLevel
  | .var _ => .zero
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

/-- Total ground decoder for `levels` terms (`13 = nil`, `14 = cons`). -/
def denLevels {Γ : Ctx FSig} : FTerm Γ levelsSort → List VLevel
  | .var _ => []
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

/-- Total ground decoder for `mask` terms (`22 = start`, `23 = off`, `24 = on`). -/
def denMask {Γ : Ctx FSig} : FTerm Γ maskSort → List Bool
  | .var _ => []
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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

theorem denNum_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ numSort) : denNum (OSLF.Binding.bind (S := FSig) σ t) = denNum t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], numSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg (· + 1) (denNum_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by rw [_ht]; simp only [termSize, argsSize]; omega

theorem denWord_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ wordSort) : denWord (OSLF.Binding.bind (S := FSig) σ t) = denWord t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], wordSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons w .nil => exact congrArg (2 * ·) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], wordSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons w .nil => exact congrArg (fun x => 2 * x + 1) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denName_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ nameSort) : denName (OSLF.Binding.bind (S := FSig) σ t) = denName t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], nameSort), ([], wordSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons p (.cons w .nil) =>
                      exact congrArg₂ SemName.str (denName_bind hΓ σ p) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], nameSort), ([], wordSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons p (.cons w .nil) =>
                      exact congrArg₂ SemName.num (denName_bind hΓ σ p) (denWord_bind hΓ σ w)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denLevel_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ levelSort) : denLevel (OSLF.Binding.bind (S := FSig) σ t) = denLevel t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], numSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons i .nil => exact congrArg VLevel.param (denNum_bind hΓ σ i)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons a .nil => exact congrArg VLevel.succ (denLevel_bind hΓ σ a)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons b .nil) =>
                      exact congrArg₂ VLevel.max (denLevel_bind hΓ σ a) (denLevel_bind hΓ σ b)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], levelSort), ([], levelSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons b .nil) =>
                      exact congrArg₂ VLevel.imax (denLevel_bind hΓ σ a) (denLevel_bind hΓ σ b)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denLevels_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ levelsSort) : denLevels (OSLF.Binding.bind (S := FSig) σ t) = denLevels t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], levelSort), ([], levelsSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons a (.cons xs .nil) =>
                      exact congrArg₂ List.cons (denLevel_bind hΓ σ a) (denLevels_bind hΓ σ xs)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by rw [_ht]; simp only [termSize, argsSize]; omega

theorem denMask_bind {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    (σ : Sub FSig Γ Δ) (t : FTerm Γ maskSort) : denMask (OSLF.Binding.bind (S := FSig) σ t) = denMask t := by
  cases _ht : t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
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
              change Args FSig ar Γ at args
              dsimp only
              split
              · rfl
              · by_cases h : ar = [([], maskSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons m .nil => exact congrArg (List.cons false) (denMask_bind hΓ σ m)
                · simp only [h, ↓reduceDIte]
              · by_cases h : ar = [([], maskSort)]
                · subst h
                  simp only [↓reduceDIte]
                  match args with
                  | .cons m .nil => exact congrArg (List.cons true) (denMask_bind hΓ σ m)
                · simp only [h, ↓reduceDIte]
              · rfl
termination_by termSize t
decreasing_by all_goals (rw [_ht]; simp only [termSize, argsSize]; omega)

theorem denNum_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ numSort) :
    denNum (rename (S := FSig) r t) = denNum t := by rw [← bind_of_ren (S := FSig)]; exact denNum_bind hΓ _ t
theorem denWord_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ wordSort) :
    denWord (rename (S := FSig) r t) = denWord t := by rw [← bind_of_ren (S := FSig)]; exact denWord_bind hΓ _ t
theorem denName_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ nameSort) :
    denName (rename (S := FSig) r t) = denName t := by rw [← bind_of_ren (S := FSig)]; exact denName_bind hΓ _ t
theorem denLevel_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ levelSort) :
    denLevel (rename (S := FSig) r t) = denLevel t := by rw [← bind_of_ren (S := FSig)]; exact denLevel_bind hΓ _ t
theorem denLevels_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ levelsSort) :
    denLevels (rename (S := FSig) r t) = denLevels t := by rw [← bind_of_ren (S := FSig)]; exact denLevels_bind hΓ _ t
theorem denMask_rename {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ) (r : Ren FSig Γ Δ) (t : FTerm Γ maskSort) :
    denMask (rename (S := FSig) r t) = denMask t := by rw [← bind_of_ren (S := FSig)]; exact denMask_bind hΓ _ t

/-! ## Section 3: Canonical `scope`/`expr` Operators, `FreeIn`, `openAt`, and `subst0` -/

def mkMM0Op (tid : Nat) (s : MM0Sort leanAlphaTheory)
    (hok : (leanAlphaTheory.termSignature tid).isSome = true)
    (ar : List (List (MM0Sort leanAlphaTheory) × MM0Sort leanAlphaTheory))
    (hret : ((leanAlphaTheory.termSignature tid).get hok).resultSort = s.val)
    (har : termArity? leanAlphaTheory ((leanAlphaTheory.termSignature tid).get hok) = some ar) :
    MM0Op leanAlphaTheory s :=
  ⟨tid, (leanAlphaTheory.termSignature tid).get hok, (Option.some_get hok).symm, hret, ar, har⟩

def opEmpty : MM0Op leanAlphaTheory scopeSort :=
  mkMM0Op 15 scopeSort (by decide) [] (by decide) (by decide)
def opPush : MM0Op leanAlphaTheory scopeSort :=
  mkMM0Op 16 scopeSort (by decide) [([], scopeSort), ([], exprSort), ([], exprSort)] (by decide) (by decide)
def opUniv : MM0Op leanAlphaTheory exprSort :=
  mkMM0Op 17 exprSort (by decide) [([], levelSort)] (by decide) (by decide)
def opConst : MM0Op leanAlphaTheory exprSort :=
  mkMM0Op 18 exprSort (by decide) [([], nameSort), ([], levelsSort)] (by decide) (by decide)
def opApp : MM0Op leanAlphaTheory exprSort :=
  mkMM0Op 19 exprSort (by decide) [([], exprSort), ([], exprSort)] (by decide) (by decide)
def opLam : MM0Op leanAlphaTheory exprSort :=
  mkMM0Op 20 exprSort (by decide) [([], exprSort), ([exprSort], exprSort)] (by decide) (by decide)
def opPi : MM0Op leanAlphaTheory exprSort :=
  mkMM0Op 21 exprSort (by decide) [([], exprSort), ([exprSort], exprSort)] (by decide) (by decide)

def mkFEmpty {Γ} : FTerm Γ scopeSort := .op (.inl (.inl opEmpty)) .nil
def mkFPush {Γ} (G : FTerm Γ scopeSort) (x A : FTerm Γ exprSort) : FTerm Γ scopeSort :=
  .op (.inl (.inl opPush)) (.cons G (.cons x (.cons A .nil)))
def mkFUniv {Γ} (l : FTerm Γ levelSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opUniv)) (.cons l .nil)
def mkFConst {Γ} (c : FTerm Γ nameSort) (ls : FTerm Γ levelsSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opConst)) (.cons c (.cons ls .nil))
def mkFApp {Γ} (f a : FTerm Γ exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opApp)) (.cons f (.cons a .nil))
def mkFLam {Γ} (A : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opLam)) (.cons A (.cons b .nil))
def mkFPi {Γ} (A : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) exprSort) : FTerm Γ exprSort :=
  .op (.inl (.inl opPi)) (.cons A (.cons b .nil))

mutual
/-- Intrinsic free-variable occurrence in an `OSLF.Binding.Term`. -/
def FreeIn {S : Signature} : {Γ : Ctx S} → {s₀ s : S.Srt} →
    Var Γ s₀ → Mettapedia.OSLF.Binding.Term S Γ s → Prop
  | _, _, _, v, .var w => sameVar v w = true
  | _, _, _, v, .op _ args => FreeInArgs v args

def FreeInArgs {S : Signature} : {as : List (List S.Srt × S.Srt)} → {Γ : Ctx S} →
    {s₀ : S.Srt} → Var Γ s₀ → Args S as Γ → Prop
  | [], _, _, _, .nil => False
  | (bs, _) :: _, _, _, v, .cons h t =>
      FreeIn (weakenVar bs v) h ∨ FreeInArgs v t
end

theorem sameVar_liftRen_weakenVar {S : Signature} {Γ Δ : Ctx S}
    (r : Ren S Γ Δ) {s₁ s₂ : S.Srt} :
    ∀ (bs : List S.Srt) (w : Var Δ s₁) (v : Var (bs ++ Γ) s₂),
      sameVar (weakenVar bs w) (liftRen r bs s₂ v) = true ↔
        ∃ (v' : Var Γ s₂), v = weakenVar bs v' ∧ sameVar w (r s₂ v') = true
  | [], w, v => ⟨fun h => ⟨v, rfl, h⟩, by rintro ⟨_, rfl, h⟩; exact h⟩
  | _ :: bs, w, .zero => by simp [weakenVar, liftRen, sameVar]
  | _ :: bs, w, .succ v => by
      simp only [weakenVar, liftRen, sameVar]
      constructor
      · intro h
        obtain ⟨v', rfl, h'⟩ := (sameVar_liftRen_weakenVar r bs w v).mp h
        exact ⟨v', rfl, h'⟩
      · rintro ⟨v', hv, h'⟩
        cases hv
        exact (sameVar_liftRen_weakenVar r bs w (weakenVar bs v')).mpr ⟨v', rfl, h'⟩

mutual
theorem freeIn_rename_iff {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s₀ s : S.Srt} (r : Ren S Γ Δ) (w : Var Δ s₀) (t : Mettapedia.OSLF.Binding.Term S Γ s),
      FreeIn w (rename r t) ↔ ∃ (s' : S.Srt) (v : Var Γ s'), FreeIn v t ∧ sameVar w (r s' v) = true
  | _, _, _, _, r, w, .var u => by
      constructor
      · intro h; exact ⟨_, u, sameVar_self u, h⟩
      · rintro ⟨_, v, hv, hr⟩
        obtain ⟨rfl, heq⟩ := sameVar_eq hv
        cases heq
        exact hr
  | _, _, _, _, r, w, .op _ args => freeInArgs_rename_iff r w args

theorem freeInArgs_rename_iff {S : Signature} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} {s₀ : S.Srt}
      (r : Ren S Γ Δ) (w : Var Δ s₀) (args : Args S as Γ),
      FreeInArgs w (renameArgs r args) ↔
        ∃ (s' : S.Srt) (v : Var Γ s'), FreeInArgs v args ∧ sameVar w (r s' v) = true
  | [], _, _, _, _, _, .nil => by simp [renameArgs, FreeInArgs]
  | (bs, _) :: _, _, _, _, r, w, .cons h t => by
      simp only [renameArgs, FreeInArgs]
      rw [freeIn_rename_iff, freeInArgs_rename_iff]
      constructor
      · rintro (⟨s', v, hv, hr⟩ | ⟨s', v, hv, hr⟩)
        · obtain ⟨v', rfl, hr'⟩ := (sameVar_liftRen_weakenVar r bs w v).mp hr
          exact ⟨s', v', .inl hv, hr'⟩
        · exact ⟨s', v, .inr hv, hr⟩
      · rintro ⟨s', v, hv | hv, hr⟩
        · exact .inl ⟨s', weakenVar bs v, hv, (sameVar_liftRen_weakenVar r bs w (weakenVar bs v)).mpr ⟨v, rfl, hr⟩⟩
        · exact .inr ⟨s', v, hv, hr⟩
end

theorem not_freeIn_rename_of_avoid {S : Signature} {Γ Δ : Ctx S} {s₀ s : S.Srt}
    (r : Ren S Γ Δ) (w : Var Δ s₀) (t : Mettapedia.OSLF.Binding.Term S Γ s)
    (havoid : ∀ (s' : S.Srt) (v : Var Γ s'), sameVar w (r s' v) = false) :
    ¬ FreeIn w (rename r t) := by
  intro h
  obtain ⟨s', v, _, hr⟩ := (freeIn_rename_iff r w t).mp h
  rw [havoid s' v] at hr
  cases hr

mutual
theorem rename_congr_freeIn {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} {r₁ r₂ : Ren S Γ Δ} (t : Mettapedia.OSLF.Binding.Term S Γ s),
      (∀ (s' : S.Srt) (v : Var Γ s'), FreeIn v t → r₁ s' v = r₂ s' v) →
      rename r₁ t = rename r₂ t
  | _, _, _, _, _, .var v, h => congrArg Mettapedia.OSLF.Binding.Term.var (h _ v (sameVar_self v))
  | _, _, _, _, _, .op o args, h => congrArg (Mettapedia.OSLF.Binding.Term.op o) (renameArgs_congr_freeIn args h)

theorem renameArgs_congr_freeIn {S : Signature} :
    ∀ {as : List (List S.Srt × S.Srt)} {Γ Δ : Ctx S} {r₁ r₂ : Ren S Γ Δ} (args : Args S as Γ),
      (∀ (s' : S.Srt) (v : Var Γ s'), FreeInArgs v args → r₁ s' v = r₂ s' v) →
      renameArgs r₁ args = renameArgs r₂ args
  | [], _, _, _, _, .nil, _ => rfl
  | (bs, _) :: _, _, _, r₁, r₂, .cons h t, hag => by
      refine congrArg₂ Args.cons (rename_congr_freeIn h fun s' v hv => ?_)
        (renameArgs_congr_freeIn t fun s' v hv => hag s' v (.inr hv))
      exact liftRen_congr_weaken bs v (fun v' hv' => hag s' v' (.inl (hv' ▸ hv)))
where
  liftRen_congr_weaken {Γ Δ : Ctx S} {r₁ r₂ : Ren S Γ Δ} {s' : S.Srt} :
      ∀ (bs : List S.Srt) (v : Var (bs ++ Γ) s'),
        (∀ v' : Var Γ s', v = weakenVar bs v' → r₁ s' v' = r₂ s' v') →
        liftRen r₁ bs s' v = liftRen r₂ bs s' v
    | [], v, h => h v rfl
    | _ :: _, .zero, _ => rfl
    | _ :: bs, .succ v, h =>
        congrArg Var.succ (liftRen_congr_weaken bs v (fun v' hv' => h v' (congrArg Var.succ hv')))
end

private theorem freeIn_liftSub_weakenVar {S : Signature} {Γ Δ : Ctx S} (σ : Sub S Γ Δ) {s₀ s' : S.Srt} :
    ∀ (bs : List S.Srt) (w : Var Δ s₀) (v : Var (bs ++ Γ) s'),
      FreeIn (weakenVar bs w) (liftSub σ bs s' v) →
      ∃ v' : Var Γ s', v = weakenVar bs v' ∧ FreeIn w (σ s' v')
  | [], w, v, h => ⟨v, rfl, h⟩
  | _ :: _, _, .zero, h => by simp [weakenVar, liftSub, FreeIn, sameVar] at h
  | _ :: bs, w, .succ v, h => by
      simp only [weakenVar, liftSub, weaken] at h
      obtain ⟨s'', u, hu, hsame⟩ := (freeIn_rename_iff (fun _ z => .succ z) (.succ (weakenVar bs w)) _).mp h
      simp only [sameVar] at hsame
      obtain ⟨rfl, hequ⟩ := sameVar_eq hsame
      cases hequ
      obtain ⟨v', rfl, hsub'⟩ := freeIn_liftSub_weakenVar σ bs w v hu
      exact ⟨v', rfl, hsub'⟩

mutual
theorem freeIn_bind_imp {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s₀ s : S.Srt} (σ : Sub S Γ Δ) (w : Var Δ s₀) (t : Mettapedia.OSLF.Binding.Term S Γ s),
      FreeIn w (OSLF.Binding.bind σ t) →
      ∃ (s' : S.Srt) (v : Var Γ s'), FreeIn v t ∧ FreeIn w (σ s' v)
  | _, _, _, _, _, _, .var u, h => ⟨_, u, sameVar_self u, h⟩
  | _, _, _, _, σ, w, .op _ args, h => freeInArgs_bind_imp σ w args h

theorem freeInArgs_bind_imp {S : Signature} :
    ∀ {as : List (MetaArity S)} {Γ Δ : Ctx S} {s₀ : S.Srt} (σ : Sub S Γ Δ) (w : Var Δ s₀) (args : Args S as Γ),
      FreeInArgs w (OSLF.Binding.bindArgs σ args) →
      ∃ (s' : S.Srt) (v : Var Γ s'), FreeInArgs v args ∧ FreeIn w (σ s' v)
  | [], _, _, _, _, _, .nil, h => False.elim h
  | (bs, _) :: _, _, _, _, σ, w, .cons hd tl, h => by
      rcases h with hh | ht
      · obtain ⟨s', v, hv, hsub⟩ := freeIn_bind_imp (liftSub σ bs) (weakenVar bs w) hd hh
        obtain ⟨v', rfl, hsub'⟩ := freeIn_liftSub_weakenVar σ bs w v hsub
        exact ⟨s', v', .inl hv, hsub'⟩
      · obtain ⟨s', v, hv, hsub⟩ := freeInArgs_bind_imp σ w tl ht
        exact ⟨s', v, .inr hv, hsub⟩
end

private theorem liftRen_inj_local {S : Signature} {Γ Δ : Ctx S} {r : Ren S Γ Δ} {s' : S.Srt} :
    ∀ (bs : List S.Srt) (v₁ v₂ : Var (bs ++ Γ) s'),
      (∀ w₁ w₂ : Var Γ s', v₁ = weakenVar bs w₁ → v₂ = weakenVar bs w₂ →
        r s' w₁ = r s' w₂ → w₁ = w₂) →
      liftRen r bs s' v₁ = liftRen r bs s' v₂ → v₁ = v₂
  | [], v₁, v₂, h, hr => h v₁ v₂ rfl rfl hr
  | _ :: _, .zero, .zero, _, _ => rfl
  | _ :: _, .zero, .succ _, _, hr => by cases hr
  | _ :: _, .succ _, .zero, _, hr => by cases hr
  | _ :: bs, .succ v₁, .succ v₂, h, hr =>
      congrArg Var.succ (liftRen_inj_local bs v₁ v₂
        (fun w₁ w₂ hw₁ hw₂ => h w₁ w₂ (congrArg Var.succ hw₁) (congrArg Var.succ hw₂))
        (Var.succ.inj hr))

mutual
/-- **Renaming injectivity on free variables**: if `r` is injective on the variables free in
`t₁` and `t₂`, then `rename r t₁ = rename r t₂` implies `t₁ = t₂`. -/
theorem rename_inj_freeIn {S : Signature} :
    ∀ {Γ Δ : Ctx S} {s : S.Srt} {r : Ren S Γ Δ}
      {t₁ t₂ : Mettapedia.OSLF.Binding.Term S Γ s},
      (∀ (s' : S.Srt) (v₁ v₂ : Var Γ s'), FreeIn v₁ t₁ → FreeIn v₂ t₂ →
        r s' v₁ = r s' v₂ → v₁ = v₂) →
      rename r t₁ = rename r t₂ → t₁ = t₂
  | _, _, _, _, .var v₁, .var v₂, hinj, heq =>
      congrArg Mettapedia.OSLF.Binding.Term.var
        (hinj _ v₁ v₂ (sameVar_self v₁) (sameVar_self v₂) (Mettapedia.OSLF.Binding.Term.var.inj heq))
  | _, _, _, _, .var _, .op _ _, _, heq => by cases heq
  | _, _, _, _, .op _ _, .var _, _, heq => by cases heq
  | _, _, _, _, .op o₁ args₁, .op o₂ args₂, hinj, heq => by
      have h1 := Mettapedia.OSLF.Binding.Term.op.inj heq
      rcases h1 with ⟨rfl, hargs⟩
      exact congrArg (Mettapedia.OSLF.Binding.Term.op o₁) (renameArgs_inj_freeIn hinj (eq_of_heq hargs))

theorem renameArgs_inj_freeIn {S : Signature} :
    ∀ {as : List (MetaArity S)} {Γ Δ : Ctx S} {r : Ren S Γ Δ}
      {args₁ args₂ : Args S as Γ},
      (∀ (s' : S.Srt) (v₁ v₂ : Var Γ s'), FreeInArgs v₁ args₁ → FreeInArgs v₂ args₂ →
        r s' v₁ = r s' v₂ → v₁ = v₂) →
      renameArgs r args₁ = renameArgs r args₂ → args₁ = args₂
  | [], _, _, _, .nil, .nil, _, _ => rfl
  | (bs, _) :: _, _, _, _, .cons h₁ tl₁, .cons h₂ tl₂, hinjA, heqA => by
      have hcons := Args.cons.inj heqA
      refine congrArg₂ Args.cons (rename_inj_freeIn ?_ hcons.1)
        (renameArgs_inj_freeIn (fun s' v₁ v₂ hv₁ hv₂ =>
          hinjA s' v₁ v₂ (.inr hv₁) (.inr hv₂)) hcons.2)
      intro s' v₁ v₂ hv₁ hv₂ hrEq
      exact liftRen_inj_local bs v₁ v₂ (fun w₁ w₂ hw₁ hw₂ =>
        hinjA s' w₁ w₂ (.inl (hw₁ ▸ hv₁)) (.inl (hw₂ ▸ hv₂))) hrEq
end

theorem weaken_inj {S : Signature} {Γ : Ctx S} {t s : S.Srt} {u₁ u₂ : Mettapedia.OSLF.Binding.Term S Γ s}
    (h : weaken (t := t) u₁ = weaken u₂) : u₁ = u₂ :=
  rename_inj_freeIn (fun _ _ _ _ _ h' => Var.succ.inj h') h

/-- Open binder `Var.zero` at ambient variable `x : Var Γ exprSort`. -/
def openAt {Γ : Ctx FSig} (x : Var Γ exprSort) :
    Ren FSig (exprSort :: Γ) Γ
  | _, .zero => x
  | _, .succ v => v

/-- Open the inner binder of a 2-binder body at `y`, keeping the outer binder at `.zero`. -/
def openAtInner {Γ : Ctx FSig} (y : Var Γ exprSort) :
    Ren FSig (exprSort :: exprSort :: Γ) (exprSort :: Γ)
  | _, .zero => .succ y
  | _, .succ v =>
      match v with
      | .zero => .zero
      | .succ w => .succ w

/-- Injectivity of `rename (openAt x)` on any two terms avoiding `.succ x`. -/
theorem rename_openAt_inj {Γ : Ctx FSig} {s : MM0Sort leanAlphaTheory}
    {x : Var Γ exprSort} {t₁ t₂ : FTerm (exprSort :: Γ) s}
    (hno₁ : ¬ FreeIn (S := FSig) (.succ x) t₁) (hno₂ : ¬ FreeIn (S := FSig) (.succ x) t₂)
    (heq : rename (S := FSig) (openAt x) t₁ = rename (S := FSig) (openAt x) t₂) : t₁ = t₂ := by
  refine rename_inj_freeIn (S := FSig) (fun s' v₁ v₂ hv₁ hv₂ hr => ?_) heq
  cases v₁ with
  | zero =>
      cases v₂ with
      | zero => rfl
      | succ w₂ =>
          change x = w₂ at hr; subst hr
          exact False.elim (hno₂ hv₂)
  | succ w₁ =>
      cases v₂ with
      | zero =>
          change w₁ = x at hr; subst hr
          exact False.elim (hno₁ hv₁)
      | succ w₂ =>
          change w₁ = w₂ at hr
          exact congrArg Var.succ hr

/-- Single-binder substitution map sending `Var.zero ↦ a` and `Var.succ w ↦ .var w`. -/
def sub0 {Γ : Ctx FSig} (a : FTerm Γ exprSort) :
    Sub FSig (exprSort :: Γ) Γ
  | _, .zero => a
  | _, .succ w => .var w

/-- Native single-binder capture-avoiding substitution `b[Var.zero := a]` on `FTerm`. -/
def subst0 {Γ : Ctx FSig} {s : MM0Sort leanAlphaTheory}
    (a : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) s) : FTerm Γ s :=
  OSLF.Binding.bind (S := FSig) (sub0 a) b

theorem subst0_var_zero {Γ : Ctx FSig} (a : FTerm Γ exprSort) : subst0 a (.var .zero) = a := rfl

theorem subst0_weaken {Γ : Ctx FSig} {s : MM0Sort leanAlphaTheory}
    (a : FTerm Γ exprSort) (b : FTerm Γ s) :
    subst0 a (weaken (t := exprSort) b) = b := by
  unfold subst0 weaken
  rw [bind_rename (S := FSig)]
  exact bind_id (S := FSig) b

theorem subst0_app {Γ : Ctx FSig} (a : FTerm Γ exprSort) (f t : FTerm (exprSort :: Γ) exprSort) :
    subst0 a (mkFApp f t) = mkFApp (subst0 a f) (subst0 a t) := rfl

theorem subst0_var_eq_openAt {Γ : Ctx FSig} {s : MM0Sort leanAlphaTheory}
    (y : Var Γ exprSort) (b : FTerm (exprSort :: Γ) s) :
    subst0 (.var y) b = rename (S := FSig) (openAt y) b := by
  unfold subst0
  have hsub : sub0 (.var y) = fun s' v => Mettapedia.OSLF.Binding.Term.var (S := FSig) (openAt y s' v) := by
    funext s' v; cases v <;> rfl
  rw [hsub]; exact bind_of_ren (S := FSig) (openAt y) b

theorem weaken_subst0 {Γ : Ctx FSig} {s : MM0Sort leanAlphaTheory}
    (a : FTerm Γ exprSort) (b : FTerm (exprSort :: Γ) s) :
    weaken (t := exprSort) (subst0 a b) =
      subst0 (weaken (t := exprSort) a)
        (rename (S := FSig) (liftRen (fun _ v => .succ v) [exprSort]) b) := by
  unfold subst0 weaken
  rw [rename_bind (S := FSig), bind_rename (S := FSig)]
  congr 1; funext s' v; cases v <;> rfl

/-! ## Section 4: Native-Binder `EvalExpr` and `ReadsScope` -/

abbrev GScope (Γ : Ctx FSig) : Type :=
  Var Γ exprSort → Option Nat

def pushGScope {Γ : Ctx FSig} (ρ : GScope Γ) : GScope (exprSort :: Γ)
  | .zero => some 0
  | .succ v => (ρ v).map Nat.succ

def pushVar {Γ : Ctx FSig} (x : Var Γ exprSort) (ρ : GScope Γ) : GScope Γ :=
  fun v => if sameVar v x then some 0 else (ρ v).map Nat.succ

def dropZeroGScope {Γ : Ctx FSig} (ρ : GScope Γ) : GScope (exprSort :: Γ)
  | .zero => none
  | .succ v => ρ v

/-- Declarative de Bruijn reading of an `FTerm Γ exprSort` under scope `ρ` into `Lean4Lean.VExpr`. -/
inductive EvalExpr : {Γ : Ctx FSig} → GScope Γ →
    FTerm Γ exprSort → VExpr → Prop where
  | var {Γ} {ρ : GScope Γ} {v : Var Γ exprSort} {i : Nat} :
      ρ v = some i → EvalExpr ρ (.var v) (.bvar i)
  | univ {Γ} {ρ : GScope Γ} {l : FTerm Γ levelSort} :
      EvalExpr ρ (mkFUniv l) (.sort (denLevel l))
  | constant {Γ} {ρ : GScope Γ} {c : FTerm Γ nameSort} {ls : FTerm Γ levelsSort} {nm : Lean.Name} :
      denName c = SemName.embed nm →
      EvalExpr ρ (mkFConst c ls) (.const nm (denLevels ls))
  | app {Γ} {ρ : GScope Γ} {f a : FTerm Γ exprSort} {ef ea : VExpr} :
      EvalExpr ρ f ef → EvalExpr ρ a ea →
      EvalExpr ρ (mkFApp f a) (.app ef ea)
  | lam {Γ} {ρ : GScope Γ} {A : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort} {eA eb : VExpr} :
      EvalExpr ρ A eA → EvalExpr (pushGScope ρ) b eb →
      EvalExpr ρ (mkFLam A b) (.lam eA eb)
  | pi {Γ} {ρ : GScope Γ} {A : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort} {eA eb : VExpr} :
      EvalExpr ρ A eA → EvalExpr (pushGScope ρ) b eb →
      EvalExpr ρ (mkFPi A b) (.forallE eA eb)

theorem EvalExpr.unique {Γ : Ctx FSig} {ρ : GScope Γ} {t : FTerm Γ exprSort} {e₁ e₂ : VExpr}
    (h₁ : EvalExpr ρ t e₁) (h₂ : EvalExpr ρ t e₂) : e₁ = e₂ := by
  induction h₁ generalizing e₂ with
  | var hv => cases h₂ with | var hv' => exact congrArg VExpr.bvar (Option.some.inj (hv.symm.trans hv'))
  | univ => cases h₂ with | univ => rfl
  | constant hnm =>
      cases h₂ with
      | constant hnm' =>
          exact congrArg (fun n => VExpr.const n _) (SemName.embed_injective (hnm.symm.trans hnm'))
  | app _ _ ihf iha => cases h₂ with | app hf ha => exact congrArg₂ VExpr.app (ihf hf) (iha ha)
  | lam _ _ ihA ihb => cases h₂ with | lam hA hb => exact congrArg₂ VExpr.lam (ihA hA) (ihb hb)
  | pi _ _ ihA ihb => cases h₂ with | pi hA hb => exact congrArg₂ VExpr.forallE (ihA hA) (ihb hb)

theorem EvalExpr.rename_scope {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    {r : Ren FSig Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : VExpr}
    (h : EvalExpr ρ₁ t e)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig) v t → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExpr ρ₂ (rename (S := FSig) r t) e := by
  induction h generalizing Δ with
  | var hv => exact .var ((hscope _ (sameVar_self _)).symm.trans hv)
  | @univ Γ ρ l =>
      change EvalExpr ρ₂ (mkFUniv (rename (S := FSig) r l)) (.sort (denLevel l))
      rw [← denLevel_rename hΓ r l]; exact .univ
  | @constant Γ ρ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (rename (S := FSig) r c) (rename (S := FSig) r ls)) (.const nm (denLevels ls))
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

theorem EvalExpr.of_rename_scope {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    {r : Ren FSig Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : VExpr}
    (h : EvalExpr ρ₂ (rename (S := FSig) r t) e)
    (hscope : ∀ v : Var Γ exprSort, FreeIn (S := FSig) v t → ρ₁ v = ρ₂ (r exprSort v)) :
    EvalExpr ρ₁ t e := by
  generalize hu : rename (S := FSig) r t = u at h
  induction h generalizing Γ ρ₁ t with
  | var hv =>
      cases t with
      | var v =>
          cases Mettapedia.OSLF.Binding.Term.var.inj hu
          exact .var ((hscope v (sameVar_self v)).trans hv)
      | op _ _ => cases hu
  | univ =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args FSig [([], levelSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons l .nil, hargs' =>
              have hl := (Args.cons.inj hargs').1
              rw [← hl]
              change EvalExpr ρ₁ (mkFUniv l) (.sort (denLevel (rename (S := FSig) r l)))
              rw [denLevel_rename hΓ r l]; exact .univ
  | constant hnm =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args FSig [([], nameSort), ([], levelsSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons c (.cons ls .nil), hargs' =>
              have h1 := Args.cons.inj hargs'
              have h2 := Args.cons.inj h1.2
              rw [← h2.1]
              change EvalExpr ρ₁ (mkFConst c ls) (.const _ (denLevels (rename (S := FSig) r ls)))
              rw [denLevels_rename hΓ r ls]
              rw [← h1.1] at hnm
              change denName (rename (S := FSig) r c) = SemName.embed _ at hnm
              rw [denName_rename hΓ r c] at hnm
              exact .constant hnm
  | app _ _ ihf iha =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args FSig [([], exprSort), ([], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons f (.cons a .nil), hargs' =>
              have h1 := Args.cons.inj hargs'
              have h2 := Args.cons.inj h1.2
              exact .app
                (ihf hΓ (fun v hv => hscope v (Or.inl hv)) h1.1)
                (iha hΓ (fun v hv => hscope v (Or.inr (Or.inl hv))) h2.1)
  | @lam Δ' ρ' _ _ _ _ _ _ ihA ihb =>
      cases t with
      | var _ => cases hu
      | op o args =>
          rcases Mettapedia.OSLF.Binding.Term.op.inj hu with ⟨rfl, hargs⟩
          change Args FSig [([], exprSort), ([exprSort], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons A (.cons b .nil), hargs' =>
              have h1 := Args.cons.inj hargs'
              have h2 := Args.cons.inj h1.2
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
          change Args FSig [([], exprSort), ([exprSort], exprSort)] Γ at args
          match args, eq_of_heq hargs with
          | .cons A (.cons b .nil), hargs' =>
              have h1 := Args.cons.inj hargs'
              have h2 := Args.cons.inj h1.2
              refine .pi (ihA hΓ (fun v hv => hscope v (Or.inl hv)) h1.1)
                (ihb (allExpr_cons hΓ) (r := liftRen r [exprSort]) (fun v hv => ?_) h2.1)
              cases v with
              | zero => rfl
              | succ w =>
                  change (ρ₁ w).map Nat.succ = (ρ' (r exprSort w)).map Nat.succ
                  rw [hscope w (Or.inr (Or.inl hv))]

theorem EvalExpr.of_weaken_dropZero {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : VExpr}
    (h : EvalExpr (dropZeroGScope ρ) (weaken (t := exprSort) t) e) : EvalExpr ρ t e :=
  h.of_rename_scope hΓ (r := fun _ v => .succ v) (fun _ _ => rfl)

theorem EvalExpr.liftN {Γ Δ : Ctx FSig} (hΓ : AllExpr Γ)
    {r : Ren FSig Γ Δ} {ρ₁ : GScope Γ} {ρ₂ : GScope Δ} {t : FTerm Γ exprSort} {e : VExpr}
    (h : EvalExpr ρ₁ t e) (k : Nat)
    (hscope : ∀ (v : Var Γ exprSort) (i : Nat), FreeIn (S := FSig) v t → ρ₁ v = some i →
      ρ₂ (r exprSort v) = some (liftVar 1 i k)) :
    EvalExpr ρ₂ (rename (S := FSig) r t) (e.liftN 1 k) := by
  induction h generalizing Δ k with
  | var hv => exact .var (hscope _ _ (sameVar_self _) hv)
  | @univ Γ ρ l =>
      change EvalExpr ρ₂ (mkFUniv (rename (S := FSig) r l)) (.sort (denLevel l))
      rw [← denLevel_rename hΓ r l]; exact .univ
  | @constant Γ ρ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (rename (S := FSig) r c) (rename (S := FSig) r ls)) (.const nm (denLevels ls))
      rw [← denLevels_rename hΓ r ls]; exact .constant ((denName_rename hΓ r c).trans hnm)
  | app _ _ ihf iha =>
      exact .app
        (ihf hΓ k (fun v i hv hi => hscope v i (Or.inl hv) hi))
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

theorem EvalExpr.pushVar_of_not_freeIn {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {x : Var Γ exprSort} {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : VExpr}
    (hno : ¬ FreeIn (S := FSig) x t) (he : EvalExpr ρ t e) :
    EvalExpr (pushVar x ρ) t e.lift := by
  have h := he.liftN hΓ (r := fun _ v => v) (ρ₂ := pushVar x ρ) 0 fun v i hv hi => by
    have hne : sameVar v x = false := by
      cases hsv : sameVar v x with
      | false => rfl
      | true => obtain ⟨_, heqv⟩ := sameVar_eq hsv; cases heqv; exact False.elim (hno hv)
    simp [pushVar, hne, hi, liftVar, Nat.add_comm]
  rw [rename_id (S := FSig)] at h
  exact h

theorem EvalExpr.weaken_pushGScope {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {t : FTerm Γ exprSort} {e : VExpr} (he : EvalExpr ρ t e) :
    EvalExpr (pushGScope ρ) (weaken (t := exprSort) t) e.lift := by
  have h := he.liftN hΓ (r := fun _ v => .succ v) (ρ₂ := pushGScope ρ) 0 fun v i _ hi => by
    change (ρ v).map Nat.succ = some (liftVar 1 i 0)
    simp [hi, liftVar, Nat.add_comm]
  exact h

theorem EvalExpr.openAt_iff {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {x : Var Γ exprSort} {ρ : GScope Γ} {b : FTerm (exprSort :: Γ) exprSort} {e : VExpr}
    (hno : ¬ FreeIn (S := FSig) (.succ x) b) :
    EvalExpr (pushGScope ρ) b e ↔ EvalExpr (pushVar x ρ) (rename (S := FSig) (openAt x) b) e := by
  have hscope : ∀ v : Var (exprSort :: Γ) exprSort, FreeIn (S := FSig) v b →
      pushGScope ρ v = pushVar x ρ (openAt x exprSort v) := by
    intro v hv
    cases v with
    | zero =>
        change some 0 = pushVar x ρ x
        simp [pushVar, sameVar_self]
    | succ w =>
        have hne : sameVar w x = false := by
          cases hsv : sameVar w x with
          | false => rfl
          | true => obtain ⟨_, heqw⟩ := sameVar_eq hsv; cases heqw; exact False.elim (hno hv)
        change (ρ w).map Nat.succ = pushVar x ρ w
        simp [pushVar, hne]
  exact ⟨fun h => h.rename_scope (allExpr_cons hΓ) hscope,
         fun h => h.of_rename_scope (allExpr_cons hΓ) hscope⟩

theorem EvalExpr.subst0_sound {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {ρ : GScope Γ} {a : FTerm Γ exprSort} {b : FTerm (exprSort :: Γ) exprSort} {ea eb : VExpr}
    (ha : EvalExpr ρ a ea) (hb : EvalExpr (pushGScope ρ) b eb) :
    EvalExpr ρ (subst0 a b) (eb.inst ea) := by
  suffices gen : ∀ {Δ Θ : Ctx FSig} (hΔ : AllExpr Δ) (hΘ : AllExpr Θ)
      (k : Nat) (σ : Sub FSig Δ Θ) {ρ₁ : GScope Δ} {ρ₂ : GScope Θ}
      {t : FTerm Δ exprSort} {et : VExpr},
      EvalExpr ρ₁ t et →
      (∀ (v : Var Δ exprSort) (i : Nat), FreeIn (S := FSig) v t → ρ₁ v = some i →
        EvalExpr ρ₂ (σ exprSort v) (VExpr.instVar i ea k)) →
      EvalExpr ρ₂ (OSLF.Binding.bind (S := FSig) σ t) (et.inst ea k) by
    refine gen (allExpr_cons hΓ) hΓ 0 (sub0 a) hb ?_
    intro v i _ hv
    cases v with
    | zero =>
        change some 0 = some i at hv; cases hv
        change EvalExpr ρ a (VExpr.instVar 0 ea 0)
        simpa [VExpr.instVar] using ha
    | succ w =>
        change (ρ w).map Nat.succ = some i at hv
        cases hw : ρ w with
        | none => rw [hw] at hv; cases hv
        | some j =>
            rw [hw] at hv; cases hv
            change EvalExpr ρ (.var w) (VExpr.instVar (j + 1) ea 0)
            simpa [VExpr.instVar] using EvalExpr.var hw
  intro Δ Θ hΔ hΘ k σ ρ₁ ρ₂ t et ht hsub
  induction ht generalizing Θ k with
  | var hv => exact hsub _ _ (sameVar_self _) hv
  | @univ Δ ρ₁ l =>
      change EvalExpr ρ₂ (mkFUniv (OSLF.Binding.bind (S := FSig) σ l)) (.sort (denLevel l))
      rw [← denLevel_bind hΔ σ l]; exact .univ
  | @constant Δ ρ₁ c ls nm hnm =>
      change EvalExpr ρ₂ (mkFConst (OSLF.Binding.bind (S := FSig) σ c) (OSLF.Binding.bind (S := FSig) σ ls))
        (.const nm (denLevels ls))
      rw [← denLevels_bind hΔ σ ls]
      exact .constant ((denName_bind hΔ σ c).trans hnm)
  | app _ _ ihf iha =>
      exact .app
        (ihf hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (iha hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inr (Or.inl hv)) hi))
  | @lam Δ' ρ' A b eA eb _ _ ihA ihb =>
      refine .lam (ihA hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΔ) (allExpr_cons hΘ) (k + 1) (liftSub σ [exprSort]) ?_)
      intro v i hv hi
      cases v with
      | zero =>
          change some 0 = some i at hi; cases hi
          simp only [VExpr.instVar, Nat.zero_lt_succ, ↓reduceIte]; exact .var rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change EvalExpr (pushGScope ρ₂) (weaken (σ exprSort w)) (VExpr.instVar (j + 1) ea (k + 1))
              rw [VExpr.instVar_succ]
              exact (hsub w j (Or.inr (Or.inl hv)) hw).weaken_pushGScope hΘ
  | @pi Δ' ρ' A b eA eb _ _ ihA ihb =>
      refine .pi (ihA hΔ hΘ k σ (fun v i hv hi => hsub v i (Or.inl hv) hi))
        (ihb (allExpr_cons hΔ) (allExpr_cons hΘ) (k + 1) (liftSub σ [exprSort]) ?_)
      intro v i hv hi
      cases v with
      | zero =>
          change some 0 = some i at hi; cases hi
          simp only [VExpr.instVar, Nat.zero_lt_succ, ↓reduceIte]; exact .var rfl
      | succ w =>
          change (ρ' w).map Nat.succ = some i at hi
          cases hw : ρ' w with
          | none => rw [hw] at hi; cases hi
          | some j =>
              rw [hw] at hi; cases hi
              change EvalExpr (pushGScope ρ₂) (weaken (σ exprSort w)) (VExpr.instVar (j + 1) ea (k + 1))
              rw [VExpr.instVar_succ]
              exact (hsub w j (Or.inr (Or.inl hv)) hw).weaken_pushGScope hΘ

/-- Valid telescope reading of an MM0 `scope` term into a Lean context `ΓL` and scope `ρ`. -/
inductive ReadsScope {Γ : Ctx FSig} :
    FTerm Γ scopeSort → List VExpr → GScope Γ → Prop where
  | empty : ReadsScope mkFEmpty [] (fun _ => none)
  | push {G : FTerm Γ scopeSort} {x : Var Γ exprSort} {A : FTerm Γ exprSort}
      {ΓL : List VExpr} {ρ : GScope Γ} {eA : VExpr} :
      ReadsScope G ΓL ρ →
      ρ x = none →
      EvalExpr ρ A eA →
      ReadsScope (mkFPush G (.var x) A) (eA :: ΓL) (pushVar x ρ)

theorem ReadsScope.freeIn_of_some {Γ : Ctx FSig}
    {G : FTerm Γ scopeSort} {ΓL : List VExpr} {ρ : GScope Γ}
    (h : ReadsScope G ΓL ρ) {v : Var Γ exprSort} {i : Nat} (hv : ρ v = some i) :
    FreeIn (S := FSig) v G := by
  induction h generalizing i with
  | empty => cases hv
  | @push G x A ΓL ρ eA _ _ _ ih =>
      unfold pushVar at hv
      cases hsv : sameVar v x with
      | true => exact Or.inr (Or.inl (by simpa [FreeIn, weakenVar] using hsv))
      | false =>
          rw [hsv] at hv
          simp only [Bool.false_eq_true, ↓reduceIte] at hv
          cases hw : ρ v with
          | none => simp [hw] at hv
          | some j => exact Or.inl (ih hw)

theorem ReadsScope.none_of_not_freeIn {Γ : Ctx FSig}
    {G : FTerm Γ scopeSort} {ΓL : List VExpr} {ρ : GScope Γ}
    (h : ReadsScope G ΓL ρ) {v : Var Γ exprSort} (hno : ¬ FreeIn (S := FSig) v G) :
    ρ v = none := by
  cases hv : ρ v with
  | none => rfl
  | some i => exact False.elim (hno (h.freeIn_of_some hv))

theorem ReadsScope.weaken {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {G : FTerm Γ scopeSort} {ΓL : List VExpr} {ρ : GScope Γ}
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
      rw [hpushEq]
      exact .push ih hnone hA'

/-! ## Section 5: Interpretation of All 20 Claim Heads, `leanSemTheory`, and `dummySite_sound` -/

/-- Semantic interpretation of a `claim` term `t : FTerm Γ claimSort` (dispatched directly on
the 20 claim constructor IDs `25..44` of `SpecTables.leanAlphaTheory`). -/
def argHead0 {S : Signature} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S} :
    Args S (([], s) :: as) Γ → Mettapedia.OSLF.Binding.Term S Γ s
  | .cons t _ => t

def argHead {S : Signature} {bs : List S.Srt} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S} :
    Args S ((bs, s) :: as) Γ → Mettapedia.OSLF.Binding.Term S (bs ++ Γ) s
  | .cons t _ => t

def argTail {S : Signature} {a : MetaArity S} {as : List (MetaArity S)} {Γ : Ctx S} :
    Args S (a :: as) Γ → Args S as Γ
  | .cons _ tl => tl

theorem argHead0_cons {S : Signature} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S}
    (t : Mettapedia.OSLF.Binding.Term S Γ s) (tl : Args S as Γ) :
    argHead0 (Args.cons (bs := []) t tl) = t := rfl

theorem argHead_cons {S : Signature} {bs : List S.Srt} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S}
    (t : Mettapedia.OSLF.Binding.Term S (bs ++ Γ) s) (tl : Args S as Γ) :
    argHead (Args.cons t tl) = t := rfl

theorem argTail_cons {S : Signature} {bs : List S.Srt} {s : S.Srt} {as : List (MetaArity S)} {Γ : Ctx S}
    (t : Mettapedia.OSLF.Binding.Term S (bs ++ Γ) s) (tl : Args S as Γ) :
    argTail (Args.cons t tl) = tl := rfl

def semClaimTerm (env : VEnv) {Γ : Ctx FSig} :
    FTerm Γ claimSort → Prop
  | .op (.inl (.inl op)) args =>
      let args' : Args FSig op.arity Γ := args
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
            ∀ (ρ : GScope Γ) (e : VExpr),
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
            ∃ (nm : Lean.Name) (ci : VConstant),
              denName c = SemName.embed nm ∧ env.constants nm = some ci ∧
              ci.uvars = denNum k ∧ ci.type.ClosedN 0 ∧
              ∀ ρ : GScope Γ, EvalExpr ρ A ci.type
          else False
      | 41 => -- equation (E: world) (k: num) (a b T: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], exprSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let k := argHead0 (argTail as0)
            let a := argHead0 (argTail (argTail as0))
            let b := argHead0 (argTail (argTail (argTail as0)))
            let T := argHead0 (argTail (argTail (argTail (argTail as0))))
            ∃ df : VDefEq,
              env.defeqs df ∧ df.uvars = denNum k ∧
              df.lhs.ClosedN 0 ∧ df.rhs.ClosedN 0 ∧ df.type.ClosedN 0 ∧
              (∀ ρ : GScope Γ, EvalExpr ρ a df.lhs) ∧
              (∀ ρ : GScope Γ, EvalExpr ρ b df.rhs) ∧
              (∀ ρ : GScope Γ, EvalExpr ρ T df.type)
          else False
      | 42 => -- lookup (G: scope) (x A: expr)
          if h : op.arity = [([], scopeSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let G := argHead0 as0
            let x := argHead0 (argTail as0)
            let A := argHead0 (argTail (argTail as0))
            ∀ (ΓL : List VExpr) (ρ : GScope Γ),
              ReadsScope G ΓL ρ →
              ∃ (i : Nat) (eA : VExpr),
                EvalExpr ρ x (.bvar i) ∧ EvalExpr ρ A eA ∧ Lookup ΓL i eA
          else False
      | 43 => -- eq (E: world) (n: num) (G: scope) (a b A: expr)
          if h : op.arity = [([], worldSort), ([], numSort), ([], scopeSort), ([], exprSort), ([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let n := argHead0 (argTail as0)
            let G := argHead0 (argTail (argTail as0))
            let a := argHead0 (argTail (argTail (argTail as0)))
            let b := argHead0 (argTail (argTail (argTail (argTail as0))))
            let A := argHead0 (argTail (argTail (argTail (argTail (argTail as0)))))
            ∀ (ΓL : List VExpr) (ρ : GScope Γ),
              ReadsScope G ΓL ρ →
              ∃ (ea eb eA : VExpr),
                EvalExpr ρ a ea ∧ EvalExpr ρ b eb ∧ EvalExpr ρ A eA ∧
                env.IsDefEq (denNum n) ΓL ea eb eA
          else False
      | 44 => -- alpha (a b: expr)
          if h : op.arity = [([], exprSort), ([], exprSort)] then
            let as0 := h ▸ args'
            let a := argHead0 as0
            let b := argHead0 (argTail as0)
            a = b
          else False
      | _ => False
  | _ => False

/-- Semantic interpretation of a `G_LeanAlpha` judgment at `emptyFrame S_world`. -/
def semJudgment (env : VEnv) (j : FJudgment) : Prop :=
  match j with
  | ⟨hd, _, .cons t .nil⟩ =>
      semClaimTerm env ((congrArg Subtype.val (mm0Head_eq_claimHead hd)) ▸ t)

/-- Semantic interpretation on the `AllExpr`-restricted judgment type (never vacuous). -/
def semClaim (env : VEnv) (j : { j : FJudgment // AllExpr j.context }) : Prop :=
  semJudgment env j.val

/-- Target `InferenceTheory` of Lean-side propositions (`Holds P ↔ P`). -/
def leanSemTheory : InferenceTheory.{0} where
  Judgment := Prop
  rule P Ps := (∀ Q ∈ Ps, Q) → P

theorem leanSemTheory_holds_iff (P : Prop) : leanSemTheory.Holds P ↔ P := by
  constructor
  · intro h
    suffices ∀ Q, leanSemTheory.Derives (fun _ => False) Q → Q from this P h
    intro Q hQ
    induction hQ with
    | hyp hf => exact False.elim hf
    | infer r _ ih => exact r ih
  · intro h
    exact InferenceTheory.Derives.infer (ps := []) (fun _ => h) (by simp)

/-- **Table-generated per-axiom soundness obligation** directly against
`SpecTables.leanAlphaTheory.theoremSignature id` (zero restated axioms). -/
def AxiomSoundAt (env : VEnv) (id : Nat) : Prop :=
  ∀ (ax : TheoremDecl) (_ : leanAlphaTheory.theoremSignature id = some ax)
    (Γ : Ctx (mm0Sig leanAlphaTheory)) (_ : AllExpr Γ)
    (assign : BoundAssign leanAlphaTheory ax Γ) (hHead : MM0Head leanAlphaTheory)
    (ok : (axiomRule? leanAlphaTheory ax Γ assign.bMap hHead).isSome = true)
    (σ : OSLF.Binding.ContextualFamily.Assignment
           (liftFrame B_world ((axiomRule? leanAlphaTheory ax Γ assign.bMap hHead).get ok).frame).arity
           (emptyFrame S_world).arity),
    (∀ p ∈ (liftRule B_world ((axiomRule? leanAlphaTheory ax Γ assign.bMap hHead).get ok)).premises,
      semJudgment env (p.instantiate σ)) →
    semJudgment env ((liftRule B_world ((axiomRule? leanAlphaTheory ax Γ assign.bMap hHead).get ok)).conclusion.instantiate σ)

/-- Soundness of MM0 dummy-variable elimination (`MM0Site.dummySite`) on all 20 claim heads. -/
theorem dummySite_sound (env : VEnv) {Γ : Ctx FSig} (hΓ : AllExpr Γ)
    {t : FTerm Γ claimSort}
    (hprem : semClaimTerm env (weaken (t := exprSort) t)) :
    semClaimTerm env t := by
  cases t with
  | var v => exact False.elim (no_var_of_ne_expr hΓ (by decide) v)
  | op o args =>
      cases o with
      | inr p => exact PEmpty.elim p.key
      | inl o1 =>
          cases o1 with
          | inr _ => exact hprem
          | inl op =>
              simp only [semClaimTerm, weaken, rename] at hprem ⊢
              rcases op with ⟨id, decl, hf, hr, ar, har⟩
              change Args FSig ar Γ at args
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
                      exact weaken_inj (S := FSig) (hprem.trans (weaken_subst0 a b).symm)
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], nameSort), ([], numSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons c (.cons k (.cons A .nil))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denName_rename hΓ, denNum_rename hΓ] at hprem
                      obtain ⟨nm, ci, hnm, hconst, huv, hcl, hA⟩ := hprem
                      exact ⟨nm, ci, hnm, hconst, huv, hcl, fun ρ => (hA (dropZeroGScope ρ)).of_weaken_dropZero hΓ⟩
                · simp [h] at hprem
              · by_cases h : ar = [([], worldSort), ([], numSort), ([], exprSort), ([], exprSort), ([], exprSort)]
                · subst h
                  match args, hprem with
                  | .cons w (.cons k (.cons a (.cons b (.cons T .nil)))), hprem =>
                      simp only [renameArgs, liftRen, ↓reduceDIte, argHead0_cons, argTail_cons] at hprem ⊢
                      rw [denNum_rename hΓ] at hprem
                      obtain ⟨df, hdf, huv, cl1, cl2, cl3, ha, hb, hT⟩ := hprem
                      exact ⟨df, hdf, huv, cl1, cl2, cl3,
                        fun ρ => (ha (dropZeroGScope ρ)).of_weaken_dropZero hΓ,
                        fun ρ => (hb (dropZeroGScope ρ)).of_weaken_dropZero hΓ,
                        fun ρ => (hT (dropZeroGScope ρ)).of_weaken_dropZero hΓ⟩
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
                      exact weaken_inj (S := FSig) hprem
                · simp [h] at hprem
              · exact False.elim hprem

/-! ## Section 6: Generic `axiomRule?` Unpacking and Instantiation Lemmas -/

abbrev axFrame {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)) :
    Frame (mm0Sig leanAlphaTheory) :=
  ⟨Fin regEntries.length,
   fun k => ((regEntries.get k).2.1.map fun p => p.1.1, (regEntries.get k).2.2)⟩

abbrev axEnv0 (ax : TheoremDecl) {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (bMap : List (Nat × Σ s : MM0Sort leanAlphaTheory, Var Γ s)) :
    VarEnv (mm0Sig leanAlphaTheory) Γ := fun i =>
  if i < ax.arguments.length then bMap.lookup i
  else (ctxVars Γ)[i - ax.arguments.length]?

abbrev axRegMap (ax : TheoremDecl) {Γ : Ctx (mm0Sig leanAlphaTheory)}
    (bMap : List (Nat × Σ s : MM0Sort leanAlphaTheory, Var Γ s))
    (regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)) :
    RegMap leanAlphaTheory (axFrame regEntries) := fun j =>
  match regEntries.findFinIdx? (fun e => e.1 == j) with
  | none => none
  | some k =>
      some ⟨k, (regEntries.get k).2.1.map fun (v, pos) =>
        match bMap.find? (fun p => @sameVar (mm0Sig leanAlphaTheory) Γ _ _ p.2.2 v.2) with
        | some (u, _) => u
        | none => ax.arguments.length + pos⟩

/-- Unpacked `ReadsTerm` representation of `axiomRule? leanAlphaTheory ax Γ assign.bMap hHead = some rule`. -/
structure UnpackedAxiomRule (ax : TheoremDecl) (Γ : Ctx (mm0Sig leanAlphaTheory))
    (assign : BoundAssign leanAlphaTheory ax Γ) (hHead : MM0Head leanAlphaTheory)
    (rule : ContextualInference (mm0JudgeArity leanAlphaTheory)) where
  regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)
  regEntriesEq : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries
  frameEq : rule.frame = axFrame regEntries
  tConcl : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) (axFrame regEntries).arity) Γ hHead.val
  conclEq : rule.conclusion = ⟨hHead, Γ, .cons (frameEq ▸ tConcl) .nil⟩
  premsF : List (Judgment (mm0JudgeArity leanAlphaTheory) (axFrame regEntries))
  premsEq : rule.premises = frameEq ▸ premsF
  readsConcl : ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap)
      ax.conclusion hHead.val tConcl
  readsHyps : List.Forall₂
      (fun premJ h => ∃ t, premJ = ⟨premJ.head, Γ, .cons t .nil⟩ ∧
        ReadsTerm (axRegMap ax assign.bMap regEntries) (axEnv0 ax assign.bMap) h premJ.head.val t)
      premsF ax.hypotheses

/-- Invert ANY successful `axiomRule?` call into its exact `ReadsTerm` readings. -/
theorem unpackAxiomRule {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ} {hHead : MM0Head leanAlphaTheory}
    {rule : ContextualInference (mm0JudgeArity leanAlphaTheory)}
    (hok : axiomRule? leanAlphaTheory ax Γ assign.bMap hHead = some rule) :
    Nonempty (UnpackedAxiomRule ax Γ assign hHead rule) := by
  obtain ⟨regEntries, hre, tC, premsF, rfl, hreadC, hhyps⟩ := axiomRule?_eq_some_inv hok
  dsimp only at hreadC hhyps
  refine ⟨⟨regEntries, hre, rfl, tC, rfl, premsF, rfl, ?_, ?_⟩⟩
  · convert hreadC using 1
    funext j; dsimp only [axRegMap]
    cases regEntries.findFinIdx? (fun e => e.1 == j) with
    | none => rfl
    | some k =>
        dsimp only; congr 1; congr 1
        refine List.map_congr_left fun ⟨v, pos⟩ _ => ?_
        cases assign.bMap.find? (fun p => @sameVar (mm0Sig leanAlphaTheory) Γ _ _ p.2.2 v.2) <;> rfl
  · convert hhyps using 1
    funext pJ hyp; congr 1; funext tH; congr 1; congr 1
    funext j; dsimp only [axRegMap]
    cases regEntries.findFinIdx? (fun e => e.1 == j) with
    | none => rfl
    | some k =>
        dsimp only; congr 1; congr 1
        refine List.map_congr_left fun ⟨v, pos⟩ _ => ?_
        cases assign.bMap.find? (fun p => @sameVar (mm0Sig leanAlphaTheory) Γ _ _ p.2.2 v.2) <;> rfl

theorem lookupVarArgs_to_ren {S : Signature} {V : Type} {decl : V → MetaArity S}
    {Γ : Ctx S} [DecidableEq S.Srt] {env : VarEnv S Γ} :
    ∀ {bs : List S.Srt} {depIdxs : List Nat}
      {vargs : Args (signature S decl) (bs.map fun s => ([], s)) Γ},
      lookupVarArgs env bs depIdxs = some vargs →
      ∃ r : Ren S bs Γ,
        (∀ (s' : S.Srt) (v : Var bs s'), argsToSub vargs s' v = .var (r s' v)) ∧
        (∀ (p : Nat) (s' : S.Srt) (v : Var bs s'),
          (ctxVars bs)[p]? = some ⟨s', v⟩ →
          ∃ d, depIdxs[p]? = some d ∧ env d = some ⟨s', r s' v⟩)
  | [], [], .nil, _ =>
      ⟨(fun _ v => nomatch v), (fun _ v => nomatch v), (fun p _ _ h => by simp [ctxVars] at h)⟩
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | s :: bs, i :: is, vargs, h => by
      simp only [lookupVarArgs, Bind.bind, Option.bind] at h
      cases he : env i with
      | none => simp [he] at h
      | some sv =>
          rcases sv with ⟨s', w⟩
          simp only [he] at h
          by_cases hs : s' = s
          · subst hs
            simp only [↓reduceDIte] at h
            cases hrest : lookupVarArgs (S := S) (decl := decl) env bs is with
            | none => rw [hrest] at h; cases h
            | some rest =>
                rw [hrest] at h
                cases h
                obtain ⟨r, hsub, hidx⟩ := lookupVarArgs_to_ren hrest
                refine ⟨fun s0 v => match v with | .zero => w | .succ v' => r s0 v', ?_, ?_⟩
                · intro s0 v; cases v with | zero => rfl | succ v' => exact hsub s0 v'
                · intro p s0 v hp
                  cases p with
                  | zero =>
                      simp only [ctxVars, List.getElem?_cons_zero, Option.some.injEq] at hp
                      cases hp; exact ⟨i, rfl, he⟩
                  | succ p' =>
                      simp only [ctxVars, List.getElem?_cons_succ, List.getElem?_map,
                        Option.map_eq_some_iff] at hp
                      obtain ⟨⟨s1, v1⟩, hv1, heqv⟩ := hp
                      cases heqv; exact hidx p' s1 v1 hv1
          · simp [hs] at h

private theorem argsToSub_inst_liftRule {F : Frame (mm0Sig leanAlphaTheory)}
    {Δ : Ctx (mm0Sig leanAlphaTheory)}
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame S_world).arity) :
    ∀ {bs : List (mm0Sig leanAlphaTheory).Srt}
      (vargs : Args (signature (mm0Sig leanAlphaTheory) F.arity) (bs.map fun s => ([], s)) Δ)
      {s' : (mm0Sig leanAlphaTheory).Srt} (v : Var bs s'),
      argsToSub (instantiateArgs σ (liftRuleArgs (B := B_world) vargs)) s' v =
        instantiate σ (liftRuleTerm (B := B_world) (argsToSub vargs s' v))
  | [], .nil, _, v => nomatch v
  | _ :: _, .cons _ _, _, .zero => rfl
  | _ :: _, .cons _ tl, _, .succ v' => argsToSub_inst_liftRule σ tl v'

/-- Instantiating a `ReadsTerm.rvar` node under `σ` produces `rename r (σ k)` directly. -/
theorem inst_reads_rvar {F : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory F}
    {Δ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Δ}
    {j : Nat} {s : MM0Sort leanAlphaTheory}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) F.arity) Δ s}
    (hread : ReadsTerm regMap env (.var j) s t)
    (hnone : env j = none)
    {k : F.Names} {depIdxs : List Nat} (hreg : regMap j = some ⟨k, depIdxs⟩)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame S_world).arity) :
    ∃ (hs : (F.arity k).2 = s) (r : Ren FSig (F.arity k).1 Δ),
      instantiate σ (liftRuleTerm (B := B_world) t) = hs ▸ rename (S := FSig) r (σ k) ∧
      ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var (F.arity k).1 s'),
        (ctxVars (F.arity k).1)[p]? = some ⟨s', v⟩ →
        ∃ d, depIdxs[p]? = some d ∧ env d = some ⟨s', r s' v⟩ := by
  generalize he : Preterm.var j = e at hread
  cases hread with
  | bvar hv => cases he; rw [hnone] at hv; cases hv
  | term op _ _ _ =>
      have := (spine_eq_term_iff (.var j) op.id _).mpr he
      simp [spine_var] at this
  | @rvar _ _ _ k' depIdxs' vargs _ hreg' hlook =>
      cases he
      have hkr := Option.some.inj (hreg'.symm.trans hreg)
      cases hkr
      obtain ⟨r, hsub, hidx⟩ := lookupVarArgs_to_ren hlook
      refine ⟨rfl, r, ?_, hidx⟩
      simp only [liftRuleTerm, instantiate]
      have hargSub : argsToSub (instantiateArgs σ (liftRuleArgs (B := B_world) vargs)) =
          fun s' v => Mettapedia.OSLF.Binding.Term.var (S := FSig) (r s' v) := by
        funext s' v
        rw [argsToSub_inst_liftRule σ vargs v, hsub s' v]; rfl
      rw [hargSub]
      exact bind_of_ren (S := FSig) r (σ k)

/-- Instantiating a `ReadsTerm.bvar` node under `σ` produces `.var v`. -/
theorem inst_reads_bvar {F : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory F}
    {Δ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Δ}
    {i : Nat} {s : MM0Sort leanAlphaTheory}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) F.arity) Δ s}
    (hread : ReadsTerm regMap env (.var i) s t)
    {s' : MM0Sort leanAlphaTheory} {v : Var Δ s'} (hv : env i = some ⟨s', v⟩)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame S_world).arity) :
    ∃ (hs : s' = s), instantiate σ (liftRuleTerm (B := B_world) t) = hs ▸ Mettapedia.OSLF.Binding.Term.var v := by
  generalize he : Preterm.var i = e at hread
  cases hread with
  | bvar hv' =>
      cases he; have hEq := Option.some.inj (hv.symm.trans hv'); cases hEq; exact ⟨rfl, rfl⟩
  | rvar hnone _ _ => cases he; rw [hv] at hnone; cases hnone
  | term op _ _ _ =>
      have := (spine_eq_term_iff (.var i) op.id _).mpr he; simp [spine_var] at this

/-- Instantiating a `ReadsTerm.term` node under `σ` exposes the exact `MM0Op` and its argument readings. -/
theorem inst_reads_term {F : Frame (mm0Sig leanAlphaTheory)} {regMap : RegMap leanAlphaTheory F}
    {Δ : Ctx (mm0Sig leanAlphaTheory)} {env : VarEnv (mm0Sig leanAlphaTheory) Δ}
    {tid : Nat} {args : List Preterm} {s : MM0Sort leanAlphaTheory}
    {t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) F.arity) Δ s}
    (hread : ReadsTerm regMap env (Preterm.applyArgs (.term tid) args) s t)
    (σ : OSLF.Binding.ContextualFamily.Assignment (liftFrame B_world F).arity (emptyFrame S_world).arity) :
    ∃ (op : MM0Op leanAlphaTheory s)
      (bargs : List (Nat × Nat × MM0Sort leanAlphaTheory))
      (rargs : List (Finset Nat × Preterm))
      (gargs : Args (signature (mm0Sig leanAlphaTheory) F.arity) op.arity Δ),
      op.id = tid ∧
      collectBoundArgs leanAlphaTheory 0 op.decl.arguments args = some bargs ∧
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

theorem regEntries_mem_spec {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries) :
    regEntries.map Prod.fst = regularPositions ax.arguments ∧
    ∀ k : Fin regEntries.length,
      ∃ s deps, ax.arguments[(regEntries.get k).1]? = some (.regular s deps) ∧
        (regEntries.get k).2.2.val = s ∧
        (regEntries.get k).2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
          ((boundPositions ax.arguments).filterMap fun u =>
            if u ∈ deps then none else assign.bMap.lookup u) := by
  suffices gen : ∀ (js : List Nat) (out : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)),
      js.mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some out →
      out.map Prod.fst = js ∧
      ∀ e ∈ out, ∃ s deps, ax.arguments[e.1]? = some (.regular s deps) ∧
        e.2.2.val = s ∧
        e.2.1 = allowedVarsIdx (S := mm0Sig leanAlphaTheory)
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
      cases h1 : axRegEntryFn leanAlphaTheory ax Γ assign.bMap j with
      | none => simp [h1, Bind.bind, Option.bind] at h
      | some e =>
          simp only [h1, Bind.bind, Option.bind] at h
          cases h2 : rest.mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) with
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
                      cases hms : mkSort? leanAlphaTheory s with
                      | none => simp [hms] at h1
                      | some ms =>
                          simp only [hms, Pure.pure, Option.some.injEq] at h1
                          subst h1
                          refine ⟨congrArg (List.cons j) hfst, fun x hx => ?_⟩
                          rcases List.mem_cons.mp hx with rfl | hx'
                          · exact ⟨s, deps, hb, mkSort?_eq_some hms, rfl⟩
                          · exact hmem x hx'

theorem ctxVars_var_pos {S : Signature} {Γ : Ctx S} :
    ∀ {s : S.Srt} (v : Var Γ s), ∃ p : Nat, (ctxVars Γ)[p]? = some (⟨s, v⟩ : Σ s' : S.Srt, Var Γ s') := by
  induction Γ with
  | nil => intro s v; nomatch v
  | cons s₀ Γ ih =>
      intro s v
      cases v with
      | zero => exact ⟨0, rfl⟩
      | succ w => obtain ⟨p, hp⟩ := ih w; exact ⟨p + 1, by simp [ctxVars, hp]⟩

theorem allowedVarsIdx_getElem {S : Signature} {Γ : Ctx S}
    (forbid : List (Σ s : S.Srt, Var Γ s))
    {p : Nat} {s' : S.Srt} {v : Var ((allowedVarsIdx (S := S) forbid).map fun q => q.1.1) s'}
    (hcv : (ctxVars ((allowedVarsIdx (S := S) forbid).map fun q => q.1.1))[p]? = some ⟨s', v⟩) :
    ∃ (w : Var Γ s') (pos : Nat),
      (allowedVarsIdx (S := S) forbid)[p]? = some (⟨s', w⟩, pos) ∧
      (ctxVars Γ)[pos]? = some ⟨s', w⟩ ∧
      ∀ f ∈ forbid, sameVar f.2 w = false := by
  have hall : ∀ q ∈ allowedVarsIdx (S := S) forbid,
      (ctxVars Γ)[q.2]? = some q.1 ∧ ∀ f ∈ forbid, sameVar f.2 q.1.2 = false := by
    intro q hq
    have hf := List.mem_filter.mp hq
    refine ⟨List.mem_zipIdx_iff_getElem?.mp hf.1, fun f hfm => ?_⟩
    have hba := hf.2
    simp only [Bool.not_eq_true', List.any_eq_false] at hba
    exact Bool.eq_false_iff.mpr fun ht => hba f hfm ht
  suffices gen : ∀ (L : List ((Σ s : S.Srt, Var Γ s) × Nat)) (p : Nat) (s' : S.Srt)
      (v : Var (L.map fun q => q.1.1) s'),
      (ctxVars (L.map fun q => q.1.1))[p]? = some ⟨s', v⟩ →
      ∃ (w : Var Γ s') (pos : Nat), L[p]? = some (⟨s', w⟩, pos) by
    obtain ⟨w, pos, hget⟩ := gen (allowedVarsIdx (S := S) forbid) p s' v hcv
    obtain ⟨hpos, hforb⟩ := hall (⟨s', w⟩, pos) (List.mem_of_getElem? hget)
    exact ⟨w, pos, hget, hpos, hforb⟩
  intro L
  induction L with
  | nil => intro p s' v _; nomatch v
  | cons hd tl ih =>
      intro p s' v h
      cases p with
      | zero =>
          simp only [List.map, ctxVars, List.getElem?_cons_zero, Option.some.injEq] at h
          rcases hd with ⟨⟨sh, wh⟩, posh⟩; cases h; exact ⟨wh, posh, rfl⟩
      | succ p' =>
          simp only [List.map, ctxVars, List.getElem?_cons_succ, List.getElem?_map,
            Option.map_eq_some_iff] at h
          obtain ⟨⟨s1, v1⟩, hv1, heqv⟩ := h; cases heqv; exact ih p' s1 v1 hv1

theorem axEnv0_depIdx_eq {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {p : Nat} {s' : MM0Sort leanAlphaTheory}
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
  dsimp only
  rw [List.getElem?_map, hget]
  dsimp only [Option.map_some]
  cases hfind : assign.bMap.find? (fun q => sameVar q.2.2 w) with
  | none =>
      refine ⟨ax.arguments.length + pos, rfl, ?_, ?_, ?_⟩
      · simp only [axEnv0, Nat.not_lt.mpr (Nat.le_add_right _ _), ↓reduceIte,
          Nat.add_sub_cancel_left, hpos]
      · intro u hlk
        have hmem : (u, ⟨s', w⟩) ∈ assign.bMap := list_lookup_mem hlk
        have hfalse := List.find?_eq_none.mp hfind (u, ⟨s', w⟩) hmem
        exact False.elim (hfalse (sameVar_self w))
      · intro u su vu hlk _
        have hbd := assign.onlyBound u (by simp [hlk])
        have hlt : u < ax.arguments.length := by
          unfold boundPositions at hbd
          exact List.mem_range.mp (List.mem_filter.mp hbd).1
        omega
  | some qu =>
      rcases qu with ⟨u, ⟨su, vu⟩⟩
      have hsame : sameVar vu w = true :=
        List.find?_some (p := fun q : Nat × (Σ s : MM0Sort leanAlphaTheory, Var Γ s) => sameVar q.2.2 w) hfind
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
            · have hne : u ≠ hd.1 := by
                intro heq
                exact (List.nodup_cons.mp hnd).1 (List.mem_map.mpr ⟨(u, ⟨su, vu⟩), htl, heq⟩)
              have hbeq : (u == hd.1) = false := beq_false_of_ne hne
              simp only [List.lookup, hbeq]
              exact ih htl (List.nodup_cons.mp hnd).2
      have hbdU : u ∈ boundPositions ax.arguments := assign.onlyBound u (by simp [hlkU])
      have hltU : u < ax.arguments.length := by
        unfold boundPositions at hbdU
        exact List.mem_range.mp (List.mem_filter.mp hbdU).1
      obtain ⟨rfl, heqv⟩ := sameVar_eq hsame
      cases heqv
      refine ⟨u, rfl, ?_, ?_, ?_⟩
      · simp only [axEnv0, hltU, ↓reduceIte]; exact hlkU
      · intro u' hlk'
        exact (assign.inj u' u su su vu vu hlk' hlkU (sameVar_self vu)).symm
      · intro u' su' vu' hlk' hne heq
        subst heq
        have := Option.some.inj (hlkU.symm.trans hlk')
        cases this
        exact absurd (sameVar_self vu) (by rw [hne]; decide)

private theorem cast_ctxVars_get {S : Signature} {Γ : Ctx S}
    {L₁ L₂ : List ((Σ s : S.Srt, Var Γ s) × Nat)} (h : L₁ = L₂)
    {p : Nat} {s' : S.Srt} {v : Var (L₁.map fun q => q.1.1) s'}
    (hp : (ctxVars (L₁.map fun q => q.1.1))[p]? = some ⟨s', v⟩) :
    (ctxVars (L₂.map fun q => q.1.1))[p]? = some ⟨s', h ▸ v⟩ := by
  subst h; exact hp

theorem rvar_depth0_fresh {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {s : Nat} {deps : Finset Nat}
    (harg : ax.arguments[(regEntries.get k).1]? = some (.regular s deps))
    {r₀ : Ren FSig ((axFrame regEntries).arity k).1 Γ}
    (hr₀ : ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u, _) => u
          | none => ax.arguments.length + pos)[p]? = some d ∧
        axEnv0 ax assign.bMap d = some ⟨s', r₀ s' v⟩)
    {u : Nat} (huBound : u ∈ boundPositions ax.arguments) (hnot : u ∉ deps)
    {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig) x (rename (S := FSig) r₀ t) := by
  obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
  obtain ⟨s0, deps0, harg0, _, hallowEq⟩ := hspec k
  have hsd := Option.some.inj (harg0.symm.trans harg); cases hsd
  refine not_freeIn_rename_of_avoid (S := FSig) r₀ x t fun s' v => ?_
  obtain ⟨p, hp⟩ := ctxVars_var_pos v
  have hcv := cast_ctxVars_get (S := mm0Sig leanAlphaTheory) hallowEq hp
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

theorem rvar_depth1_props {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {s : Nat} {deps : Finset Nat}
    (harg : ax.arguments[(regEntries.get k).1]? = some (.regular s deps))
    {u : Nat} {x : Var Γ exprSort} (hx : assign.bMap.lookup u = some ⟨exprSort, x⟩)
    {r₀ : Ren FSig ((axFrame regEntries).arity k).1 Γ}
    {r₁ : Ren FSig ((axFrame regEntries).arity k).1 (exprSort :: Γ)}
    (hr₀ : ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        axEnv0 ax assign.bMap d = some ⟨s', r₀ s' v⟩)
    (hr₁ : ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u exprSort (axEnv0 ax assign.bMap) d = some ⟨s', r₁ s' v⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig) (.succ x) (rename (S := FSig) r₁ t) ∧
    rename (S := FSig) (openAt x) (rename (S := FSig) r₁ t) = rename (S := FSig) r₀ t ∧
    (u ∉ deps → u ∈ boundPositions ax.arguments → rename (S := FSig) r₁ t = weaken (t := exprSort) (rename (S := FSig) r₀ t)) ∧
    (∀ u' y, u' ≠ u → u' ∈ boundPositions ax.arguments → u' ∉ deps →
      assign.bMap.lookup u' = some ⟨exprSort, y⟩ → ¬ FreeIn (S := FSig) (.succ y) (rename (S := FSig) r₁ t)) := by
  have hslot : ∀ (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (s' = exprSort ∧ HEq (r₀ s' v) x ∧ HEq (r₁ s' v) (Var.zero : Var (exprSort :: Γ) exprSort)) ∨
      (sameVar x (r₀ s' v) = false ∧ r₁ s' v = .succ (r₀ s' v)) := by
    intro s' v
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨_, deps0, _, _, hallowEq⟩ := hspec k
    have hcv := cast_ctxVars_get (S := mm0Sig leanAlphaTheory) hallowEq hp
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
      rcases Sigma.mk.inj_iff.mp h1 with ⟨hs', h1v⟩
      subst hs'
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
  · refine not_freeIn_rename_of_avoid (S := FSig) r₁ (.succ x) t fun s' v => ?_
    rcases hslot s' v with ⟨rfl, _, h1⟩ | ⟨hne, h1⟩
    · rw [eq_of_heq h1]; rfl
    · rw [h1]; exact (sameVar_fsig_eq x (r₀ s' v)).trans hne
  · refine (rename_comp (S := FSig) r₁ (openAt x) t).trans ?_
    congr 1; funext s' v
    rcases hslot s' v with ⟨rfl, h0, h1⟩ | ⟨_, h1⟩
    · rw [eq_of_heq h0, eq_of_heq h1]; rfl
    · rw [h1]; rfl
  · intro hnot huBd
    have hnoX := rvar_depth0_fresh hre harg hr₀ huBd hnot hx t
    refine (rename_congr_freeIn (S := FSig) t (r₂ := fun s' v => .succ (r₀ s' v)) fun s' v hv => ?_).trans
      (rename_comp (S := FSig) r₀ (fun _ v => .succ v) t).symm
    rcases hslot s' v with ⟨rfl, h0, _⟩ | ⟨_, h1⟩
    · have hr0eq := eq_of_heq h0
      exact False.elim (hnoX ((freeIn_rename_iff (S := FSig) r₀ x t).mpr
        ⟨exprSort, v, hv, by rw [hr0eq]; exact (sameVar_fsig_eq x x).trans (sameVar_self x)⟩))
    · exact h1
  · intro u' y _ hu'Bd hnot' hy
    have hnoY := rvar_depth0_fresh hre harg hr₀ hu'Bd hnot' hy t
    intro hfree
    obtain ⟨s', v, hv, hsame⟩ := (freeIn_rename_iff (S := FSig) r₁ (.succ y) t).mp hfree
    rcases hslot s' v with ⟨rfl, _, h1⟩ | ⟨_, h1⟩
    · rw [eq_of_heq h1] at hsame; simp [sameVar] at hsame
    · rw [h1] at hsame; exact hnoY ((freeIn_rename_iff (S := FSig) r₀ y t).mpr ⟨s', v, hv, hsame⟩)

theorem rvar_depth2_props {ax : TheoremDecl} {Γ : Ctx (mm0Sig leanAlphaTheory)}
    {assign : BoundAssign leanAlphaTheory ax Γ}
    {regEntries : List (Nat × List ((Σ s : MM0Sort leanAlphaTheory, Var Γ s) × Nat) × MM0Sort leanAlphaTheory)}
    (hre : (regularPositions ax.arguments).mapM (axRegEntryFn leanAlphaTheory ax Γ assign.bMap) = some regEntries)
    {k : Fin regEntries.length} {u₁ u₂ : Nat} (hneU : u₁ ≠ u₂)
    {y : Var Γ exprSort} (hy : assign.bMap.lookup u₂ = some ⟨exprSort, y⟩)
    {r₁ : Ren FSig ((axFrame regEntries).arity k).1 (exprSort :: Γ)}
    {r₂ : Ren FSig ((axFrame regEntries).arity k).1 (exprSort :: exprSort :: Γ)}
    (hr₁ : ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap) d = some ⟨s', r₁ s' v⟩)
    (hr₂ : ∀ (p : Nat) (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (ctxVars ((axFrame regEntries).arity k).1)[p]? = some ⟨s', v⟩ →
      ∃ d, ((regEntries.get k).2.1.map fun (v, pos) =>
          match assign.bMap.find? (fun q => sameVar q.2.2 v.2) with
          | some (u0, _) => u0
          | none => ax.arguments.length + pos)[p]? = some d ∧
        VarEnv.cons u₂ exprSort (VarEnv.cons u₁ exprSort (axEnv0 ax assign.bMap)) d = some ⟨s', r₂ s' v⟩)
    (t : FTerm ((axFrame regEntries).arity k).1 ((axFrame regEntries).arity k).2) :
    ¬ FreeIn (S := FSig) (.succ (.succ y)) (rename (S := FSig) r₂ t) ∧
    rename (S := FSig) (openAtInner y) (rename (S := FSig) r₂ t) = rename (S := FSig) r₁ t := by
  have hslot : ∀ (s' : MM0Sort leanAlphaTheory) (v : Var ((axFrame regEntries).arity k).1 s'),
      (s' = exprSort ∧ HEq (r₂ s' v) (Var.zero : Var (exprSort :: exprSort :: Γ) exprSort) ∧
        HEq (r₁ s' v) (Var.succ y : Var (exprSort :: Γ) exprSort)) ∨
      (s' = exprSort ∧ HEq (r₂ s' v) (Var.succ Var.zero : Var (exprSort :: exprSort :: Γ) exprSort) ∧
        HEq (r₁ s' v) (Var.zero : Var (exprSort :: Γ) exprSort)) ∨
      (∃ w : Var Γ s', sameVar y w = false ∧ r₂ s' v = .succ (.succ w) ∧ r₁ s' v = .succ w) := by
    intro s' v
    obtain ⟨p, hp⟩ := ctxVars_var_pos v
    obtain ⟨_, hspec⟩ := regEntries_mem_spec hre
    obtain ⟨_, deps0, _, _, hallowEq⟩ := hspec k
    have hcv := cast_ctxVars_get (S := mm0Sig leanAlphaTheory) hallowEq hp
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
      rcases Sigma.mk.inj_iff.mp h2 with ⟨hs', h2v⟩
      subst hs'
      have hne21 : d ≠ u₁ := hneU.symm
      have hbd2 : d ∈ boundPositions ax.arguments := assign.onlyBound d (by simp [hy])
      have hlt2 : d < ax.arguments.length := by
        unfold boundPositions at hbd2; exact List.mem_range.mp (List.mem_filter.mp hbd2).1
      simp only [VarEnv.cons, hne21, ↓reduceIte, axEnv0, hlt2] at h1
      have h1' : Option.map
          (fun x : Σ s : MM0Sort leanAlphaTheory, Var Γ s =>
            (⟨x.fst, x.snd.succ⟩ : Σ s : MM0Sort leanAlphaTheory, Var (exprSort :: Γ) s))
          (some (⟨exprSort, y⟩ : Σ s : MM0Sort leanAlphaTheory, Var Γ s)) =
          some ⟨exprSort, r₁ exprSort v⟩ := by
        rw [← hy]; exact h1
      have h1v := (Sigma.mk.inj_iff.mp (Option.some.inj h1')).2
      exact .inl ⟨rfl, h2v.symm, h1v.symm⟩
    · by_cases hdu1 : d = u₁
      · subst hdu1
        simp only [VarEnv.cons, hdu2, ↓reduceIte, Option.map_some, Option.some.injEq] at h1 h2
        rcases Sigma.mk.inj_iff.mp h1 with ⟨hs', h1v⟩
        subst hs'
        have h2v := (Sigma.mk.inj_iff.mp h2).2
        exact .inr (.inl ⟨rfl, h2v.symm, h1v.symm⟩)
      · simp only [VarEnv.cons, hdu2, hdu1, ↓reduceIte, henv0, Option.map_some, Option.some.injEq] at h1 h2
        have h1eq : Var.succ w = r₁ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h1).2
        have h2eq : Var.succ (Var.succ w) = r₂ s' v := eq_of_heq (Sigma.mk.inj_iff.mp h2).2
        have hneY : sameVar y w = false := by
          cases hsv : sameVar y w with
          | false => rfl
          | true => obtain ⟨rfl, heqw⟩ := sameVar_eq hsv; cases heqw; exact False.elim (hdu2 (hdu u₂ hy))
        exact .inr (.inr ⟨w, hneY, h2eq.symm, h1eq.symm⟩)
  constructor
  · refine not_freeIn_rename_of_avoid (S := FSig) r₂ (.succ (.succ y)) t fun s' v => ?_
    rcases hslot s' v with ⟨rfl, h2, _⟩ | ⟨rfl, h2, _⟩ | ⟨w, hneY, h2, _⟩
    · rw [eq_of_heq h2]; rfl
    · rw [eq_of_heq h2]; rfl
    · rw [h2]; exact (sameVar_fsig_eq y w).trans hneY
  · refine (rename_comp (S := FSig) r₂ (openAtInner y) t).trans ?_
    congr 1; funext s' v
    rcases hslot s' v with ⟨rfl, h2, h1⟩ | ⟨rfl, h2, h1⟩ | ⟨w, _, h2, h1⟩
    · rw [eq_of_heq h2, eq_of_heq h1]; rfl
    · rw [eq_of_heq h2, eq_of_heq h1]; rfl
    · rw [h2, h1]; rfl

end Mettapedia.Languages.MM0.LeanLogic.LeanAlphaSemantics
