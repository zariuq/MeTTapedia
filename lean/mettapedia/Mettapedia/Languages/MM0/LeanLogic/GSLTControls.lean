module

meta import Lean
public import Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
public meta import Mettapedia.Languages.MM0.LeanLogic.SpecTables
public meta import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands
-- `import all` is required so kernel reduction can evaluate hidden stdlib & spec-parser bodies on the counterexample specs.
import all Init.Data.ByteArray.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Basic
import all Init.Data.String.Legacy
import all Init.Data.UInt.Basic
import all Mettapedia.Languages.MM0.SpecParserSoundness.Composition
import all Mettapedia.Languages.MM0.SpecParserSoundness.Statements

/-!
# Package 2a Negative Controls for MM0-as-GSLT and `LeanLogic.module`

This module formalizes four negative controls validating the exact boundaries of Theorems (ii)–(iii)
and the source-level readers:

1. **Control #1 (Counterexample 1 — why literal `Kernel.Derives ↔ GSLT.Holds` fails in general
   for MM0 tables with binders)**:
   In the certified 5-declaration MM0 table `ce1` (`lam {x: expr}: expr x > expr`, `P`, `Q`,
   `a1 {x}: P x (lam x x)`, `a2 {x} (e: expr): P x e > Q e`), MM0's disjoint-variable condition
   on `a2` inspects the raw bound variable name `x` inside `lam x x`. Under native GSLT binders,
   `lam x x` is alpha-identical to `lam y y` (which does not mention `x`), so `mm0Presentation ce1`
   derives `Q (lam(^0))` (`ctrl1_gslt_holds`). Literally in MM0, NO `Q e` is derivable under any
   dummy extension (`ctrl1_literal_mm0_unprovable`), because `ce1` has no explicit alpha axioms.

2. **Control #2 (Counterexample 2 — why literal `↔` fails even inside `core.mm0 + alpha.mm0`
   for non-`eq` `subst` claims)**:
   In the certified `leanAlphaTheory` (`core.mm0 + alpha.mm0`) with bound variables `x₀, x₁`,
   `subst x₀ (univ base) (lam x₁ (univ base) x₁) (lam x₁ (univ base) x₁)` and
   `subst x₀ (univ base) (lam x₀ (univ base) x₀) (lam x₀ (univ base) x₀)` read to the exact same
   native-binder GSLT term (`ctrl2_same_gslt_reading_and_holds`), and the `x₁` variant is literally
   derivable by one `substFresh` step (`ctrl2_x1_derivable`). Yet the `x₀` variant is literally
   unprovable under every dummy extension (`ctrl2_x0_literal_unprovable`), because `core.mm0`'s
   `subst` rules require syntactic binder disjointness and `alpha.mm0` provides alpha-closure only
   for `eq` (`eqAlpha`), not for `subst`.

3. **Control #3 (Mutated MM0 axiom in raw `mm0-rs join alpha.mm0` bytes)**:
   An in-memory elaborator reads the on-disk `core.mm0` and `alpha.mm0` (leaving disk untouched),
   mutates `axiom alphaRefl (a: expr): $ alpha a a $;` to
   `axiom alphaRefl (a: expr): $ alpha (app a a) (app a a) $;`, and kernel-certifies the mutated
   bytes via `specVerifyBytes?_sound`. While `mm0Presentation leanAlphaTheory` derives
   `alpha (univ base) (univ base)` (`ctrl3_unmutated_gslt_holds`), the mutated GSLT presentation
   refuses it (`ctrl3_mutated_gslt_refused`).

4. **Control #4 (Mutated `LeanLogic.module` copies)**:
   An in-memory elaborator reads the on-disk `metta/gslt/module/LeanLogic.module` (leaving disk
   untouched), applies two syntactic mutations (swapping the two premises of `Beta`, and removing
   the `Formation { Expr : eq; }` block), and runs both through the real `Judgments.splitFile` and
   `Commands.elabModuleFile` frontend. The kernel proves that the swapped-`Beta` copy still parses
   through `LeanLogicSource.core?` yet yields a distinct `rules?` list (`ctrl4_mutated_beta_rules_ne`),
   and that the missing-formation copy is refused with `rules? = none` (`ctrl4_missing_formation_refused`).
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.LeanLogic.GSLTControls

open Mettapedia.OSLF.Binding (Signature Ctx Var Term Args)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Judgment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open Mettapedia.GSLT.Compilation.Correctness (Presentation)
open Mettapedia.Languages.MM0.Kernel
open Mettapedia.Languages.MM0.SpecGrammarStage1
open Mettapedia.Languages.MM0.SpecGrammarStage2
open Mettapedia.Languages.MM0.SpecParserSoundness (specVerifyBytes? specVerifyBytes?_sound)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness
open Mettapedia.Languages.MM0.LeanLogic.SpecTables
open Mettapedia.Languages.MM0.LeanLogic.GSLTEquivalence
open scoped Mettapedia.Languages.MM0.LeanLogic.SpecTables

/-! ## Local in-memory mutation elaborators (disk files remain untouched) -/

@[expose] public section

scoped syntax (name := mm0MutatedAlphaBundleCmd) "#mm0_mutated_alpha_bundle " str str : command
scoped syntax (name := mutatedLeanLogicCmd) "#mutated_lean_logic_module " str : command

end

public meta section

open _root_.Lean Elab Command
open Mettapedia.GSLT.LanguageDef.ModuleSource

private def replaceExactOnce (haystack needle repl : String) : Option String :=
  match haystack.splitOn needle with
  | [before, after] => some (before ++ repl ++ after)
  | _ => none

@[command_elab mm0MutatedAlphaBundleCmd]
def elabMM0MutatedAlphaBundle : CommandElab := fun stx => do
  let `(#mm0_mutated_alpha_bundle $coreRel:str $alphaRel:str) := stx | throwUnsupportedSyntax
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let coreText ← IO.FS.readFile (dir / coreRel.getString)
  let alphaText ← IO.FS.readFile (dir / alphaRel.getString)
  let joinedText ← match joinCoreAndAlphaText coreText alphaText with
    | .ok s => pure s
    | .error err => throwError err
  let needle := "axiom alphaRefl (a: expr): $ alpha a a $;"
  let repl := "axiom alphaRefl (a: expr): $ alpha (app a a) (app a a) $;"
  let some mutatedText := replaceExactOnce joinedText needle repl
    | throwError "could not locate unique `alphaRefl` axiom in joined alpha.mm0 text"
  elabMM0SpecDefs `mutatedAlpha mutatedText

@[command_elab mutatedLeanLogicCmd]
def elabMutatedLeanLogic : CommandElab := fun stx => do
  let `(#mutated_lean_logic_module $rel:str) := stx | throwUnsupportedSyntax
  let target := ((System.FilePath.mk (← getFileName)).parent.getD ".") / rel.getString
  let origText ← IO.FS.readFile target
  let betaNeedle :=
    "      Beta . A:Expr, e:Expr -> Expr, B:Expr -> Expr, a:Expr |\n" ++
    "        fresh x:Expr in {with lookup(x, A) in {eq(?e[x], ?e[x], ?B[x])}},\n" ++
    "        eq(a, a, A)\n" ++
    "        |- eq(\"lean:app\"(\"lean:lam\"(A, ^x.?e[x]), a), ?e[a], ?B[a]);"
  let betaRepl :=
    "      Beta . A:Expr, e:Expr -> Expr, B:Expr -> Expr, a:Expr |\n" ++
    "        eq(a, a, A),\n" ++
    "        fresh x:Expr in {with lookup(x, A) in {eq(?e[x], ?e[x], ?B[x])}}\n" ++
    "        |- eq(\"lean:app\"(\"lean:lam\"(A, ^x.?e[x]), a), ?e[a], ?B[a]);"
  let some betaMutText := replaceExactOnce origText betaNeedle betaRepl
    | throwError "could not locate unique `Beta` inference in LeanLogic.module"
  let formNeedle := "    Formation { Expr : eq; }\n"
  let some noFormText := replaceExactOnce origText formNeedle ""
    | throwError "could not locate unique `Formation` block in LeanLogic.module"
  let elabIntoNamespace (ns : Name) (src : String) : CommandElabM Unit := do
    let (lang, n, blocks) ← Judgments.splitFile src (ns.toString ++ ".module")
    let currNs ← getCurrNamespace
    withScope (fun sc => { sc with currNamespace := currNs ++ ns }) do
      Commands.elabModuleFile (ns.toString ++ ".module") lang
      let blockId := mkIdent (n.getId ++ `judgments)
      elabCommand (← `(def $blockId : List (String × Judgments.Blocks) := $blocks))
  elabIntoNamespace `MutatedBeta betaMutText
  elabIntoNamespace `MutatedNoForm noFormText

end

/-! ## Control #1: Counterexample 1 (`P x (lam x x)` / `Q` with no alpha axioms) -/

@[expose] public section

#mm0_spec_inline ce1 "delimiter $ ( $ $ ) $;
strict provable sort wff;
sort expr;
term lam {x: expr}: expr x > expr;
term P : expr > expr > wff;
term Q : expr > wff;
axiom a1 {x: expr}: $ P x (lam x x) $;
axiom a2 {x: expr} (e: expr): $ P x e $ > $ Q e $;
"

theorem ce1Theory_verified_isSome :
    (specVerifyBytes? ce1Bytes ce1Decls).isSome = true := by
  decide +kernel

theorem ce1Theory_verified :
    specVerifyBytes? ce1Bytes ce1Decls = some ce1Theory :=
  specVerifyBytes?_eq_applyDecls ce1Theory_verified_isSome

theorem ce1Theory_meaning :
    ∃ entries,
      SpecFileMeaning ce1Bytes entries ∧
      (∀ entries', SpecFileMeaning ce1Bytes entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries ce1Decls = some ce1Theory ∧
      Kernel.Theory.WellFormed ce1Theory := by
  obtain ⟨entries, hmean, huniq, hver, _, hwf, _⟩ := specVerifyBytes?_sound ce1Theory_verified
  exact ⟨entries, hmean, huniq, hver, hwf⟩

theorem ce1Theory_tableWF : tableWF ce1Theory = true := by decide +kernel

theorem ce1Theory_binderSortsNonFree : binderSortsNonFree ce1Theory = true := by decide +kernel

/-- Target context `[.bound 1]` (`{x₀ : expr}`) and conclusion `Q (lam x₀ x₀)`. -/
def ce1Ctx : Context := [.bound 1]
def ce1Lam (x : Nat) : Preterm := Preterm.applyArgs (.term 0) [.var x, .var x]
def ce1P (x : Nat) (e : Preterm) : Preterm := Preterm.applyArgs (.term 1) [.var x, e]
def ce1Q (e : Preterm) : Preterm := Preterm.applyArgs (.term 2) [e]
def ce1Concl : Preterm := ce1Q (ce1Lam 0)

private theorem ce1_sigs :
    (ce1Theory.sortSignature 0 = some { strict := true, provable := true }) ∧
    (ce1Theory.sortSignature 1 = some {}) ∧
    (ce1Theory.termSignature 0 = some ⟨[.bound 1, .regular 1 {0}], 1, ∅⟩) ∧
    (ce1Theory.termSignature 1 = some ⟨[.regular 1 ∅, .regular 1 ∅], 0, ∅⟩) ∧
    (ce1Theory.termSignature 2 = some ⟨[.regular 1 ∅], 0, ∅⟩) ∧
    (ce1Theory.theoremSignature 0 = some ⟨[.bound 1], [], ce1P 0 (ce1Lam 0)⟩) ∧
    (ce1Theory.theoremSignature 1 = some ⟨[.bound 1, .regular 1 ∅], [ce1P 0 (.var 1)], ce1Q (.var 1)⟩) ∧
    (∀ p ∈ ce1Theory.theorems, p.1 = 0 ∨ p.1 = 1) := by
  decide +kernel

theorem ce1_ctx_wf : Context.WellFormed ce1Theory.sortSignature ce1Ctx := by
  have h0 : Context.WellFormed ce1Theory.sortSignature [] := .nil []
  exact context_wf_append_bound h0 ce1_sigs.2.1 rfl

theorem ce1_ctx_ground : GroundRegular ce1Ctx := by
  intro b hb _ _ heq
  simp only [ce1Ctx, List.mem_singleton] at hb
  rw [hb] at heq; cases heq

theorem ce1_concl_typed : Preterm.HasType ce1Theory.termSignature ce1Ctx ce1Concl [] 0 := by
  have h0 : Preterm.HasType ce1Theory.termSignature ce1Ctx (.var 0) [] 1 := .var (binder := .bound 1) rfl
  have hlam : Preterm.HasType ce1Theory.termSignature ce1Ctx (ce1Lam 0) [] 1 :=
    hasType_applyArgs_of_fits ce1_sigs.2.2.1 (.cons (.bound rfl) (.cons (.regular h0) .nil))
  exact hasType_applyArgs_of_fits ce1_sigs.2.2.2.2.1 (.cons (.regular hlam) .nil)

/-- **Control #1 (Positive GSLT side)**: `mm0Presentation ce1Theory` derives `Q (lam(^0))`
because native GSLT binders identify `lam x₀ x₀` with `lam x₁ x₁`, making `a2` fire! -/
theorem ctrl1_gslt_holds :
    ∃ (Γ : Ctx (mm0Sig ce1Theory)) (env : VarEnv (mm0Sig ce1Theory) Γ)
      (B : Frame (mm0Sig ce1Theory)) (regMap : RegMap ce1Theory B)
      (hd : MM0Head ce1Theory)
      (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig ce1Theory) B.arity) Γ hd.val),
      CtxReading ce1Theory ce1Ctx Γ env B regMap ∧
      RegBijective ce1Theory B regMap ∧
      hd.val.val = 0 ∧
      ReadsTerm regMap env ce1Concl hd.val t ∧
      (mm0Presentation ce1Theory).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ := by
  obtain ⟨Γ, env, B, regMap, _, hregF, hcr⟩ := ctxReading_of_wf ce1_ctx_wf
  have hbij := regBijective_of_ctxRegularFrame hregF
  obtain ⟨ms, t, hms, hread⟩ := ReadsTerm.of_hasType ce1Theory_tableWF ce1_ctx_wf hcr ce1_concl_typed
  let hd : MM0Head ce1Theory := ⟨ms, ⟨{ strict := true, provable := true }, hms.symm ▸ ce1_sigs.1, rfl⟩⟩
  refine ⟨Γ, env, B, regMap, hd, t, hcr, hbij, hms, hread, ?_⟩
  apply (derivesAlpha_nil_iff_holds ce1Theory_tableWF ce1Theory_binderSortsNonFree
    ce1_ctx_wf ce1_ctx_ground hcr hbij (hms.symm ▸ ce1_concl_typed) hread).mp
  -- Derive `Q (lam 0 0)` in `DerivesAlpha ce1Theory [.bound 1] []` via dummy `1` + two `alphaConv` steps
  have hdum : DummyAllowedVal ce1Theory 1 := ⟨{}, ce1_sigs.2.1, rfl, rfl⟩
  refine DerivesAlpha.dummy hdum (by simp [ce1Concl, ce1Q, ce1Lam, Preterm.applyArgs, Preterm.VarsBelow, ce1Ctx]) ?_
  let ctx2 : Context := [.bound 1, .bound 1]
  have hctx2 : ce1Ctx ++ [Binder.bound 1] = ctx2 := rfl
  rw [hctx2]
  have hα_lam : ∀ (i j : Nat), ctx2[i]? = some (.bound 1) → ctx2[j]? = some (.bound 1) →
      AlphaEq ce1Theory ctx2 (ce1Lam i) (ce1Lam j) := by
    intro i j hi hj
    refine .term ce1_sigs.2.2.1 rfl rfl (fun p s hp => by
      rcases p with _ | _ | p <;> simp at hp
      subst hp; exact ⟨i, j, rfl, rfl, hi, hj⟩) ?_
    intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
    rcases p with _ | _ | p
    · simp at hp
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hbd : boundDeps [.bound 1, .regular 1 {0}] {0} = [0] := by decide
      rw [hbd] at hext; simp [extractBoundPairs] at hext; subst hext
      exact .bvar hi hj (Or.inl ⟨rfl, rfl⟩)
    · simp at hp
  -- Step 1: `a1 {0}` derives `P 0 (lam 0 0)`
  have hadm1 : Substitution.Admissible ce1Theory.termSignature [.bound 1] ctx2 [.var 0] := by
    refine ⟨.cons (.bound rfl) .nil, ?_⟩
    intro entry hmem _ _ _ other hoth hndep _
    change entry ∈ [((Binder.bound 1, Preterm.var 0), 0)] at hmem
    change other ∈ [((Binder.bound 1, Preterm.var 0), 0)] at hoth
    simp only [List.mem_singleton] at hmem hoth
    subst hmem; subst hoth
    exact hndep (by simp [Binder.DependsOn])
  have dP0 : DerivesAlpha ce1Theory ctx2 [] (ce1P 0 (ce1Lam 0)) :=
    .theoremApp (inst := ⟨[], ce1P 0 (ce1Lam 0)⟩) ce1_sigs.2.2.2.2.2.1
      ⟨hadm1, .nil, (Preterm.substitute_eq_some_iff _ _ _).mp rfl⟩ .nil
  -- Step 2: `alphaConv` renames `lam 0 0` to `lam 1 1` -> `P 0 (lam 1 1)`
  have hαP : AlphaEq ce1Theory ctx2 (ce1P 0 (ce1Lam 0)) (ce1P 0 (ce1Lam 1)) := by
    refine .term ce1_sigs.2.2.2.1 rfl rfl (fun p s hp => by rcases p with _ | _ | p <;> simp at hp) ?_
    intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
    rcases p with _ | _ | p
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs; exact .bvar rfl rfl rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs; simpa [AlphaEq] using hα_lam 0 1 rfl rfl
    · simp at hp
  have dP1 : DerivesAlpha ce1Theory ctx2 [] (ce1P 0 (ce1Lam 1)) := .alphaConv hαP dP0
  -- Step 3: `a2 {0} (lam 1 1)` derives `Q (lam 1 1)` (valid because `0` does not occur in `lam 1 1`!)
  have hlam1_ty : Preterm.HasType ce1Theory.termSignature ctx2 (ce1Lam 1) [] 1 :=
    hasType_applyArgs_of_fits ce1_sigs.2.2.1 (.cons (.bound rfl) (.cons (.regular (.var (binder := .bound 1) rfl)) .nil))
  have hadm2 : Substitution.Admissible ce1Theory.termSignature [.bound 1, .regular 1 ∅] ctx2 [.var 0, ce1Lam 1] := by
    refine ⟨.cons (.bound rfl) (.cons (.regular hlam1_ty) .nil), ?_⟩
    intro entry hmem sort image heq other hoth hndep hhv
    change entry ∈ [((Binder.bound 1, Preterm.var 0), 0), ((Binder.regular 1 ∅, ce1Lam 1), 1)] at hmem
    change other ∈ [((Binder.bound 1, Preterm.var 0), 0), ((Binder.regular 1 ∅, ce1Lam 1), 1)] at hoth
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem hoth
    rcases hmem with rfl | rfl
    · cases heq
      rcases hoth with rfl | rfl
      · exact hndep (by simp [Binder.DependsOn])
      · have hg2 : GroundRegular ctx2 := by
          intro b hb _ _ heqb; simp [ctx2] at hb; rw [hb] at heqb; cases heqb
        have hoc := (hasVar_iff_occurs_of_groundRegular hg2 rfl (ce1Lam 1)).mp hhv
        cases hoc with
        | function hf => cases hf with
          | function h0 => cases h0
          | argument ha => cases ha
        | argument hb => cases hb
    · cases heq
  have dQ1 : DerivesAlpha ce1Theory ctx2 [] (ce1Q (ce1Lam 1)) :=
    .theoremApp (inst := ⟨[ce1P 0 (ce1Lam 1)], ce1Q (ce1Lam 1)⟩) ce1_sigs.2.2.2.2.2.2.1
      ⟨hadm2, (Substitution.substituteList_eq_some_iff _ _ _).mp rfl,
        (Preterm.substitute_eq_some_iff _ _ _).mp rfl⟩ (.cons dP1 .nil)
  -- Step 4: `alphaConv` renames `lam 1 1` back to `lam 0 0` -> `Q (lam 0 0)`
  have hαQ : AlphaEq ce1Theory ctx2 (ce1Q (ce1Lam 1)) (ce1Q (ce1Lam 0)) := by
    refine .term ce1_sigs.2.2.2.2.1 rfl rfl (fun p s hp => by rcases p with _ | p <;> simp at hp) ?_
    intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
    rcases p with _ | p
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs; simpa [AlphaEq] using hα_lam 1 0 rfl rfl
    · simp at hp
  exact .alphaConv hαQ dQ1

/-- **Control #1 (Negative literal MM0 side)**: literally in MM0, NO `Q e` is derivable in `ce1`
under ANY dummy extension! -/
theorem ctrl1_literal_mm0_unprovable (dummies : List Nat) (e : Preterm) :
    ¬ Kernel.Derives ce1Theory.termSignature ce1Theory.definitionSignature ce1Theory.theoremSignature
        (ce1Ctx ++ dummies.map Binder.bound) [] (ce1Q e) := by
  let ctx := ce1Ctx ++ dummies.map Binder.bound
  have hg : GroundRegular ctx := ce1_ctx_ground.append_dummies dummies
  have hinv : ∀ c, Kernel.Derives ce1Theory.termSignature ce1Theory.definitionSignature
      ce1Theory.theoremSignature ctx [] c →
      (∀ x u, c = ce1P x u → Preterm.Occurs x u) ∧ (∀ u, c ≠ ce1Q u) := by
    intro c hd
    refine @Kernel.Derives.rec ce1Theory.termSignature ce1Theory.definitionSignature ce1Theory.theoremSignature ctx []
      (motive_1 := fun c _ =>
        (∀ x u, c = ce1P x u → Preterm.Occurs x u) ∧ (∀ u, c ≠ ce1Q u))
      (motive_2 := fun es _ =>
        ∀ c ∈ es, (∀ x u, c = ce1P x u → Preterm.Occurs x u) ∧ (∀ u, c ≠ ce1Q u))
      ?_ ?_ ?_ ?_ ?_ c hd
    · intro _ hm; cases hm
    · intro index decl args inst hsig hinst _ hprems
      have hlen := List.Forall₂.length_eq hinst.admissible.1
      rcases ce1_sigs.2.2.2.2.2.2.2 (index, decl) (list_lookup_mem hsig) with rfl | rfl
      · cases hsig.symm.trans ce1_sigs.2.2.2.2.2.1
        rcases args with _ | ⟨a0, _ | _⟩ <;> simp at hlen
        cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
        | bound _hx =>
            rename_i x
            have hc := substitutes_of_eval hinst.conclusion (r := ce1P x (ce1Lam x)) rfl
            rw [hc]
            refine ⟨fun x' u heq => ?_, fun u heq => ?_⟩
            · obtain ⟨_, hargs⟩ := applyArgs_term_inj heq; simp at hargs
              rcases hargs with ⟨rfl, rfl⟩
              exact .argument .var
            · have := (applyArgs_term_inj heq).1; simp at this
      · cases hsig.symm.trans ce1_sigs.2.2.2.2.2.2.1
        rcases args with _ | ⟨a0, _ | ⟨u, _ | _⟩⟩ <;> simp at hlen
        cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
        | bound hx =>
            rename_i x
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [ce1P x u]) rfl
            have hoc := (hprems _ (by rw [hhypsEq]; exact List.mem_cons_self)).1 x u rfl
            have hhv := (hasVar_iff_occurs_of_groundRegular hg hx u).mpr hoc
            have hzip0 : ([Binder.bound 1, Binder.regular 1 ∅].zip [.var x, u])[0]? = some (.bound 1, .var x) := rfl
            have hzip1 : ([Binder.bound 1, Binder.regular 1 ∅].zip [.var x, u])[1]? = some (.regular 1 ∅, u) := rfl
            exact False.elim (hinst.admissible.2 ((.bound 1, .var x), 0) (List.mem_zipIdx_iff_getElem?.mpr hzip0)
              1 x rfl ((.regular 1 ∅, u), 1) (List.mem_zipIdx_iff_getElem?.mpr hzip1)
              (by simp [Binder.DependsOn]) hhv)
    · intro _ _ _ hconv _ ih
      have hEq := hconv.eq_of_no_definitions (tableWF_defFree ce1Theory_tableWF)
      exact hEq ▸ ih
    · intro _ hm; cases hm
    · intro _ _ _ _ ih1 ih2 x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ih1
      · exact ih2 x hx'
  intro hd
  exact (hinv (ce1Q e) hd).2 e rfl

/-! ## Control #2: Counterexample 2 (`subst` inside `core.mm0 + alpha.mm0`) -/

def ctrl2Ctx : Context := [.bound exprSortIdx, .bound exprSortIdx]
def ctrl2UnivBase : Preterm := mkUniv (.term baseTermIdx)
def ctrl2IdLam (y : Nat) : Preterm := mkLam (.var y) ctrl2UnivBase (.var y)
def ctrl2SubstX1 : Preterm := mkSubst (.var 0) ctrl2UnivBase (ctrl2IdLam 1) (ctrl2IdLam 1)
def ctrl2SubstX0 : Preterm := mkSubst (.var 0) ctrl2UnivBase (ctrl2IdLam 0) (ctrl2IdLam 0)

theorem ctrl2_ctx_wf : Context.WellFormed leanAlphaTheory.sortSignature ctrl2Ctx := by
  have h0 : Context.WellFormed leanAlphaTheory.sortSignature [] := .nil []
  have h1 := context_wf_append_bound h0 (by decide : leanAlphaTheory.sortSignature exprSortIdx = some {}) rfl
  exact context_wf_append_bound h1 (by decide : leanAlphaTheory.sortSignature exprSortIdx = some {}) rfl

theorem ctrl2_ctx_ground : GroundRegular ctrl2Ctx := by
  intro b hb _ _ heq
  simp only [ctrl2Ctx, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> cases heq

private theorem ctrl2_base_typed {ctx : Context} : LHasType ctx (.term baseTermIdx) levelSortIdx :=
  .term (rfl : leanAlphaTheory.termSignature baseTermIdx = some ⟨[], levelSortIdx, ∅⟩)

private theorem ctrl2_univ_typed {ctx : Context} : LHasType ctx ctrl2UnivBase exprSortIdx :=
  hasType_mkUniv ctrl2_base_typed

theorem ctrl2_x1_typed : LHasType ctrl2Ctx ctrl2SubstX1 claimSortIdx :=
  hasType_applyArgs_of_fits td_subst
    (.cons (.bound rfl) (.cons (.regular ctrl2_univ_typed)
      (.cons (.regular (hasType_mkLam rfl ctrl2_univ_typed (.var (binder := .bound exprSortIdx) rfl)))
        (.cons (.regular (hasType_mkLam rfl ctrl2_univ_typed (.var (binder := .bound exprSortIdx) rfl))) .nil))))

theorem ctrl2_x0_typed : LHasType ctrl2Ctx ctrl2SubstX0 claimSortIdx :=
  hasType_applyArgs_of_fits td_subst
    (.cons (.bound rfl) (.cons (.regular ctrl2_univ_typed)
      (.cons (.regular (hasType_mkLam rfl ctrl2_univ_typed (.var (binder := .bound exprSortIdx) rfl)))
        (.cons (.regular (hasType_mkLam rfl ctrl2_univ_typed (.var (binder := .bound exprSortIdx) rfl))) .nil))))

/-- **Control #2 (Positive MM0 side for `x₁`)**: literally derivable in 1 `substFresh` step. -/
theorem ctrl2_x1_derivable : LDerives ctrl2Ctx [] ctrl2SubstX1 := by
  refine derives_substFresh ctrl2_ctx_ground rfl ctrl2_univ_typed
    (hasType_mkLam rfl ctrl2_univ_typed (.var (binder := .bound exprSortIdx) rfl)) ?_ ?_
  · intro hoc; cases hoc with
    | function hf => cases hf
    | argument ha => cases ha
  · intro hoc; cases hoc with
    | function hf1 => cases hf1 with
      | function hf2 => cases hf2 with
        | function h0 => cases h0
        | argument h1 => cases h1
      | argument hA => cases hA with
        | function hf => cases hf
        | argument ha => cases ha
    | argument hb => cases hb

/-- **Control #2 (GSLT coincidence)**: `ctrl2SubstX1` and `ctrl2SubstX0` read to the exact same
native-binder GSLT term, and `(mm0Presentation leanAlphaTheory).Holds` holds for it! -/
theorem ctrl2_same_gslt_reading_and_holds :
    ∃ (Γ : Ctx (mm0Sig leanAlphaTheory)) (env : VarEnv (mm0Sig leanAlphaTheory) Γ)
      (B : Frame (mm0Sig leanAlphaTheory)) (regMap : RegMap leanAlphaTheory B)
      (hd : MM0Head leanAlphaTheory)
      (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val),
      CtxReading leanAlphaTheory ctrl2Ctx Γ env B regMap ∧
      RegBijective leanAlphaTheory B regMap ∧
      hd.val.val = claimSortIdx ∧
      ReadsTerm regMap env ctrl2SubstX1 hd.val t ∧
      ReadsTerm regMap env ctrl2SubstX0 hd.val t ∧
      (mm0Presentation leanAlphaTheory).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ := by
  obtain ⟨Γ, env, B, regMap, _, hregF, hcr⟩ := ctxReading_of_wf ctrl2_ctx_wf
  have hbij := regBijective_of_ctxRegularFrame hregF
  have hα_lam : ∀ {ρ : List (Nat × Nat)}, LAlphaEqUnder ctrl2Ctx ρ (ctrl2IdLam 1) (ctrl2IdLam 0) := by
    intro ρ
    refine .term td_lam rfl rfl (fun p s hp => by
      rcases p with _ | _ | _ | p <;> simp at hp
      subst hp; exact ⟨1, 0, rfl, rfl, rfl, rfl⟩) ?_
    intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
    rcases p with _ | _ | _ | p
    · simp at hp
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs
      exact alphaEqUnder_refl_of_atomic ctrl2_ctx_wf ctrl2_ctx_ground (by decide) ctrl2_base_typed |> fun hbase =>
        .term td_univ rfl rfl (fun q _ hq => by rcases q with _ | q <;> simp at hq) (fun q sq dq u1 u2 ps hq hu1 hu2 hx => by
          rcases q with _ | q
          · simp only [List.getElem?_cons_zero, Option.some.injEq, Binder.regular.injEq] at hq hu1 hu2
            obtain ⟨rfl, rfl⟩ := hq; subst hu1; subst hu2
            have hps : ps = [] := by simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hx; exact hx.symm
            subst hps; simpa using hbase
          · simp at hq)
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [(1, 0)] := by
        rw [boundDeps_lam] at hext; simp [extractBoundPairs] at hext; exact hext.symm
      subst hpairs
      exact .bvar rfl rfl (Or.inl ⟨rfl, rfl⟩)
    · simp at hp
  have hα_sub : AlphaEq leanAlphaTheory ctrl2Ctx ctrl2SubstX1 ctrl2SubstX0 := by
    refine .term td_subst rfl rfl (fun p s hp => by
      rcases p with _ | _ | _ | _ | p <;> simp at hp
      subst hp; exact ⟨0, 0, rfl, rfl, rfl, rfl⟩) ?_
    intro p s deps a₁ a₂ pairs hp ha1 ha2 hext
    rcases p with _ | _ | _ | _ | p
    · simp at hp
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs
      simpa [LAlphaEq, AlphaEq] using alphaEq_refl_of_hasType ctrl2_ctx_ground ctrl2_univ_typed
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [(0, 0)] := by
        rw [boundDeps_subst] at hext; simp [extractBoundPairs] at hext; exact hext.symm
      subst hpairs
      exact hα_lam
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Binder.regular.injEq] at hp ha1 ha2
      obtain ⟨rfl, rfl⟩ := hp; subst ha1; subst ha2
      have hpairs : pairs = [] := by
        simp only [boundDeps_empty, extractBoundPairs, Option.some.injEq] at hext; exact hext.symm
      subst hpairs
      exact hα_lam
    · simp at hp
  obtain ⟨ms, t, hr1, hr0⟩ :=
    (alphaEq_iff_readTerm_eq leanAlphaTheory_tableWF ctrl2_ctx_wf hcr hbij ctrl2_x1_typed ctrl2_x0_typed).mp hα_sub
  obtain ⟨ms', _, hms', hr1'⟩ := ReadsTerm.of_hasType leanAlphaTheory_tableWF ctrl2_ctx_wf hcr ctrl2_x1_typed
  have hmsEq : ms.val = claimSortIdx := (congrArg Subtype.val (hr1.deterministic hr1').1).trans hms'
  let hd : MM0Head leanAlphaTheory := ⟨ms, ⟨{ strict := true, provable := true },
    hmsEq.symm ▸ (by decide : leanAlphaTheory.sortSignature claimSortIdx = some { strict := true, provable := true }), rfl⟩⟩
  refine ⟨Γ, env, B, regMap, hd, t, hcr, hbij, hmsEq, hr1, hr0, ?_⟩
  exact derives_nil_sound leanAlphaTheory_tableWF ctrl2_ctx_wf hcr (dummies := []) (fun _ h => by cases h)
    (by simp [ctrl2SubstX1, ctrl2IdLam, ctrl2UnivBase, mkSubst, mkLam, mkUniv, Preterm.applyArgs, Preterm.VarsBelow, ctrl2Ctx])
    hr1 (by simpa using ctrl2_x1_derivable)

private theorem ctrl2_subst_axioms :
    (leanAlphaTheory.theoremSignature substVarAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅], [],
        mkSubst (.var 0) (.var 1) (.var 0) (.var 1)⟩) ∧
    (leanAlphaTheory.theoremSignature substFreshAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx ∅], [],
        mkSubst (.var 0) (.var 1) (.var 2) (.var 2)⟩) ∧
    (leanAlphaTheory.theoremSignature substAppAxIdx = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx ∅, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkSubst (.var 0) (.var 1) (.var 2) (.var 4),
         mkSubst (.var 0) (.var 1) (.var 3) (.var 5)],
        mkSubst (.var 0) (.var 1) (mkApp (.var 2) (.var 3)) (mkApp (.var 4) (.var 5))⟩) ∧
    (leanAlphaTheory.theoremSignature substLamAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx ∅,
        .regular exprSortIdx (insert 0 {1}), .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 2) (.var 3) (.var 4),
         mkSubst (.var 0) (.var 2) (.var 5) (.var 6)],
        mkSubst (.var 0) (.var 2) (mkLam (.var 1) (.var 3) (.var 5)) (mkLam (.var 1) (.var 4) (.var 6))⟩) ∧
    (leanAlphaTheory.theoremSignature substPiAxIdx = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx ∅,
        .regular exprSortIdx {0}, .regular exprSortIdx ∅,
        .regular exprSortIdx (insert 0 {1}), .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 2) (.var 3) (.var 4),
         mkSubst (.var 0) (.var 2) (.var 5) (.var 6)],
        mkSubst (.var 0) (.var 2) (mkPi (.var 1) (.var 3) (.var 5)) (mkPi (.var 1) (.var 4) (.var 6))⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Control #2 (Negative literal MM0 side for `x₀`)**: literally in `core.mm0 + alpha.mm0`,
`ctrl2SubstX0` is unprovable under EVERY dummy extension! -/
theorem ctrl2_x0_literal_unprovable (dummies : List Nat) :
    ¬ LDerives (ctrl2Ctx ++ dummies.map Binder.bound) [] ctrl2SubstX0 := by
  intro hd
  have hg : GroundRegular (ctrl2Ctx ++ dummies.map Binder.bound) := ctrl2_ctx_ground.append_dummies dummies
  have hinv : ∀ c, LDerives (ctrl2Ctx ++ dummies.map Binder.bound) [] c → c ≠ ctrl2SubstX0 := by
    intro c hd
    refine @Kernel.Derives.rec leanAlphaTheory.termSignature leanAlphaTheory.definitionSignature
      leanAlphaTheory.theoremSignature (ctrl2Ctx ++ dummies.map Binder.bound) []
      (motive_1 := fun c _ => c ≠ ctrl2SubstX0)
      (motive_2 := fun _ _ => True)
      ?_ ?_ ?_ trivial (fun _ _ _ _ => trivial) c hd
    · intro _ hm; cases hm
    · intro index decl args inst hsig hinst _ _ heqConcl
      have hheadInst : headTermIdx inst.conclusion = some substTermIdx := by
        rw [heqConcl, ctrl2SubstX0, mkSubst, headTermIdx_applyArgs]
      have hheadDecl : headTermIdx decl.conclusion = some substTermIdx := by
        have hheadNotNone : ∀ p ∈ leanAlphaTheory.theorems, (headTermIdx p.2.conclusion).isSome = true := by
          decide +kernel
        have hs := hheadNotNone (index, decl) (list_lookup_mem hsig)
        cases hht : headTermIdx decl.conclusion with
        | none => rw [hht] at hs; simp at hs
        | some tid =>
            have h1 := headTermIdx_subst hinst.conclusion hht
            rw [h1] at hheadInst; cases hheadInst; exact rfl
      have hrange := leanAlpha_subst_axioms_range (index, decl) (list_lookup_mem hsig) hheadDecl
      have hlen := List.Forall₂.length_eq hinst.admissible.1
      rcases (show index = 54 ∨ index = 55 ∨ index = 56 ∨ index = 57 ∨ index = 58 by omega)
        with rfl | rfl | rfl | rfl | rfl
      · cases hsig.symm.trans ctrl2_subst_axioms.1
        rcases args with _ | ⟨a0, _ | ⟨a, _ | _⟩⟩ <;> simp at hlen
        have hc := substitutes_of_eval hinst.conclusion (r := mkSubst a0 a a0 a) rfl
        rw [heqConcl] at hc
        have hargs := (applyArgs_term_inj hc).2; simp at hargs
        cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
        | bound _ =>
            rw [hargs.1] at hargs
            simp [ctrl2IdLam, mkLam, Preterm.applyArgs] at hargs
      · cases hsig.symm.trans ctrl2_subst_axioms.2.1
        rcases args with _ | ⟨a0, _ | ⟨a, _ | ⟨b, _ | _⟩⟩⟩ <;> simp at hlen
        cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
        | bound _hx =>
            rename_i x
            have hc := substitutes_of_eval hinst.conclusion (r := mkSubst (.var x) a b b) rfl
            rw [heqConcl] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            obtain ⟨rfl, _, rfl, _⟩ := hargs
            have hnb := admissible_dv_bound_regular hg hinst.admissible (i := 0) (j := 2) rfl rfl rfl rfl (by simp)
            exact hnb (.argument .var)
      · cases hsig.symm.trans ctrl2_subst_axioms.2.2.1
        rcases args with _ | ⟨a0, _ | ⟨a, _ | ⟨f, _ | ⟨u, _ | ⟨f', _ | ⟨u', _ | _⟩⟩⟩⟩⟩⟩ <;> simp at hlen
        have hc := substitutes_of_eval hinst.conclusion (r := mkSubst a0 a (mkApp f u) (mkApp f' u')) rfl
        rw [heqConcl] at hc
        have hargs := (applyArgs_term_inj hc).2; simp at hargs
        have := (applyArgs_term_inj hargs.2.2.1).1
        simp [lamTermIdx, appTermIdx] at this
      · cases hsig.symm.trans ctrl2_subst_axioms.2.2.2.1
        rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a, _ | ⟨A, _ | ⟨A', _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
        cases admissible_fits_at hinst.admissible (p := 0) rfl rfl with
        | bound _hx =>
            rename_i x
            cases admissible_fits_at hinst.admissible (p := 1) rfl rfl with
            | bound _hy =>
                rename_i y
                have hne := admissible_dv_bound_bound hg hinst.admissible (i := 0) (j := 1) (by decide) rfl rfl rfl rfl
                have hc := substitutes_of_eval hinst.conclusion
                  (r := mkSubst (.var x) a (mkLam (.var y) A b) (mkLam (.var y) A' b')) rfl
                rw [heqConcl] at hc
                have hargs := (applyArgs_term_inj hc).2; simp at hargs
                obtain ⟨rfl, _, hlamEq, _⟩ := hargs
                have hlamArgs := (applyArgs_term_inj hlamEq).2; simp at hlamArgs
                exact hne hlamArgs.1
      · cases hsig.symm.trans ctrl2_subst_axioms.2.2.2.2
        rcases args with _ | ⟨a0, _ | ⟨a1, _ | ⟨a, _ | ⟨A, _ | ⟨A', _ | ⟨b, _ | ⟨b', _ | _⟩⟩⟩⟩⟩⟩⟩ <;> simp at hlen
        have hc := substitutes_of_eval hinst.conclusion
          (r := mkSubst a0 a (mkPi a1 A b) (mkPi a1 A' b')) rfl
        rw [heqConcl] at hc
        have hargs := (applyArgs_term_inj hc).2; simp at hargs
        have := (applyArgs_term_inj hargs.2.2.1).1
        simp [lamTermIdx, piTermIdx] at this
    · intro _ _ _ hconv _ ih
      have hEq := hconv.eq_of_no_definitions (tableWF_defFree leanAlphaTheory_tableWF)
      exact hEq ▸ ih
  exact hinv ctrl2SubstX0 hd rfl

/-! ## Control #3: Mutated `alphaRefl` in raw `mm0-rs join alpha.mm0` bytes -/

set_option maxRecDepth 200000 in
#mm0_mutated_alpha_bundle "../../../../../../metta/mm0/lean/core.mm0" "../../../../../../metta/mm0/lean/alpha.mm0"

set_option maxRecDepth 200000 in
theorem mutatedAlphaTheory_verified_isSome :
    (specVerifyBytes? mutatedAlphaBytes mutatedAlphaDecls).isSome = true := by
  decide +kernel

theorem mutatedAlphaTheory_verified :
    specVerifyBytes? mutatedAlphaBytes mutatedAlphaDecls = some mutatedAlphaTheory :=
  specVerifyBytes?_eq_applyDecls mutatedAlphaTheory_verified_isSome

theorem mutatedAlphaTheory_meaning :
    ∃ entries,
      SpecFileMeaning mutatedAlphaBytes entries ∧
      (∀ entries', SpecFileMeaning mutatedAlphaBytes entries' → entries' = entries) ∧
      Kernel.SpecificationAdmission.verify? entries mutatedAlphaDecls = some mutatedAlphaTheory ∧
      Kernel.Theory.WellFormed mutatedAlphaTheory := by
  obtain ⟨entries, hmean, huniq, hver, _, hwf, _⟩ := specVerifyBytes?_sound mutatedAlphaTheory_verified
  exact ⟨entries, hmean, huniq, hver, hwf⟩

set_option maxRecDepth 200000 in
theorem mutatedAlphaTheory_tableWF : tableWF mutatedAlphaTheory = true := by decide +kernel

set_option maxRecDepth 200000 in
theorem mutatedAlphaTheory_binderSortsNonFree : binderSortsNonFree mutatedAlphaTheory = true := by decide +kernel

/-- **Control #3 (Bytes differ)**: mutated raw bytes are strictly longer than `leanAlphaBytes`. -/
theorem ctrl3_bytes_ne : mutatedAlphaBytes ≠ leanAlphaBytes := by
  intro h
  have hlen : mutatedAlphaBytes.length = leanAlphaBytes.length := congrArg List.length h
  have hne : mutatedAlphaBytes.length ≠ leanAlphaBytes.length := by decide +kernel
  exact hne hlen

/-- **Control #3 (Decoded theories differ)**: axiom `74` (`alphaRefl`) changed in the decoded table. -/
theorem ctrl3_theories_ne : mutatedAlphaTheory ≠ leanAlphaTheory := by
  intro h
  have h74 := congrArg (fun T => T.theoremSignature alphaReflAxIdx) h
  have hmut : mutatedAlphaTheory.theoremSignature alphaReflAxIdx =
      some ⟨[.regular exprSortIdx ∅], [], mkAlpha (mkApp (.var 0) (.var 0)) (mkApp (.var 0) (.var 0))⟩ := rfl
  have horig : leanAlphaTheory.theoremSignature alphaReflAxIdx =
      some ⟨[.regular exprSortIdx ∅], [], mkAlpha (.var 0) (.var 0)⟩ := rfl
  rw [hmut, horig] at h74
  cases h74

def ctrl3AlphaClaim : Preterm := mkAlpha ctrl2UnivBase ctrl2UnivBase

/-- **Control #3 (Unmutated GSLT presentation derives `alpha (univ base) (univ base)`)**. -/
theorem ctrl3_unmutated_gslt_holds :
    ∃ (Γ : Ctx (mm0Sig leanAlphaTheory)) (env : VarEnv (mm0Sig leanAlphaTheory) Γ)
      (B : Frame (mm0Sig leanAlphaTheory)) (regMap : RegMap leanAlphaTheory B)
      (hd : MM0Head leanAlphaTheory)
      (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig leanAlphaTheory) B.arity) Γ hd.val),
      CtxReading leanAlphaTheory [] Γ env B regMap ∧
      RegBijective leanAlphaTheory B regMap ∧
      hd.val.val = claimSortIdx ∧
      ReadsTerm regMap env ctrl3AlphaClaim hd.val t ∧
      (mm0Presentation leanAlphaTheory).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ := by
  have hwf0 : Context.WellFormed leanAlphaTheory.sortSignature [] := .nil []
  obtain ⟨Γ, env, B, regMap, _, hregF, hcr⟩ := ctxReading_of_wf hwf0
  have hbij := regBijective_of_ctxRegularFrame hregF
  have hty : LHasType [] ctrl3AlphaClaim claimSortIdx :=
    hasType_applyArgs_of_fits td_alpha (.cons (.regular ctrl2_univ_typed) (.cons (.regular ctrl2_univ_typed) .nil))
  obtain ⟨ms, t, hms, hread⟩ := ReadsTerm.of_hasType leanAlphaTheory_tableWF hwf0 hcr hty
  let hd : MM0Head leanAlphaTheory := ⟨ms, ⟨{ strict := true, provable := true },
    hms.symm ▸ (by decide : leanAlphaTheory.sortSignature claimSortIdx = some { strict := true, provable := true }), rfl⟩⟩
  refine ⟨Γ, env, B, regMap, hd, t, hcr, hbij, hms, hread, ?_⟩
  exact derives_nil_sound leanAlphaTheory_tableWF hwf0 hcr (dummies := []) (fun _ h => by cases h)
    (by simp [ctrl3AlphaClaim, ctrl2UnivBase, mkAlpha, mkUniv, Preterm.applyArgs, Preterm.VarsBelow])
    hread (by simpa [LDerives, ctrl3AlphaClaim] using derives_alphaRefl ctrl2_univ_typed)

private theorem mutatedAlpha_profile :
    (mutatedAlphaTheory.sortSignature claimSortIdx = some { strict := true, provable := true }) ∧
    (mutatedAlphaTheory.termSignature baseTermIdx = some ⟨[], levelSortIdx, ∅⟩) ∧
    (mutatedAlphaTheory.termSignature univTermIdx = some ⟨[.regular levelSortIdx ∅], exprSortIdx, ∅⟩) ∧
    (mutatedAlphaTheory.termSignature alphaTermIdx = some ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅], claimSortIdx, ∅⟩) ∧
    (mutatedAlphaTheory.theorems.all (fun p =>
      (headTermIdx p.2.conclusion).isSome &&
      (if headTermIdx p.2.conclusion == some alphaTermIdx then decide (74 ≤ p.1 && p.1 ≤ 80) else true)) = true) := by
  decide +kernel

private theorem mutatedAlpha_ax_bundle :
    (mutatedAlphaTheory.theoremSignature 74 = some
      ⟨[.regular exprSortIdx ∅], [], mkAlpha (mkApp (.var 0) (.var 0)) (mkApp (.var 0) (.var 0))⟩) ∧
    (mutatedAlphaTheory.theoremSignature 75 = some
      ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkAlpha (.var 0) (.var 1), mkAlpha (.var 1) (.var 2)], mkAlpha (.var 0) (.var 2)⟩) ∧
    (mutatedAlphaTheory.theoremSignature 76 = some
      ⟨[.regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅, .regular exprSortIdx ∅],
        [mkAlpha (.var 0) (.var 1), mkAlpha (.var 2) (.var 3)],
        mkAlpha (mkApp (.var 0) (.var 2)) (mkApp (.var 1) (.var 3))⟩) ∧
    (mutatedAlphaTheory.theoremSignature 77 = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx {0}, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkAlpha (.var 1) (.var 2), mkAlpha (.var 3) (.var 4)],
        mkAlpha (mkLam (.var 0) (.var 1) (.var 3)) (mkLam (.var 0) (.var 2) (.var 4))⟩) ∧
    (mutatedAlphaTheory.theoremSignature 78 = some
      ⟨[.bound exprSortIdx, .regular exprSortIdx {0}, .regular exprSortIdx {0},
        .regular exprSortIdx {0}, .regular exprSortIdx {0}],
        [mkAlpha (.var 1) (.var 2), mkAlpha (.var 3) (.var 4)],
        mkAlpha (mkPi (.var 0) (.var 1) (.var 3)) (mkPi (.var 0) (.var 2) (.var 4))⟩) ∧
    (mutatedAlphaTheory.theoremSignature 79 = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx (insert 0 {1}),
        .regular exprSortIdx {0}, .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 1) (.var 3) (.var 4)],
        mkAlpha (mkLam (.var 0) (.var 2) (.var 3)) (mkLam (.var 1) (.var 2) (.var 4))⟩) ∧
    (mutatedAlphaTheory.theoremSignature 80 = some
      ⟨[.bound exprSortIdx, .bound exprSortIdx, .regular exprSortIdx (insert 0 {1}),
        .regular exprSortIdx {0}, .regular exprSortIdx {1}],
        [mkSubst (.var 0) (.var 1) (.var 3) (.var 4)],
        mkAlpha (mkPi (.var 0) (.var 2) (.var 3)) (mkPi (.var 1) (.var 2) (.var 4))⟩) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Control #3 (Mutated GSLT presentation refuses `alpha (univ base) (univ base)`)**:
after mutating `alphaRefl` in the raw `.mm0` bytes, no derivation in `mm0Presentation mutatedAlphaTheory`
can produce `alpha (univ base) (univ base)`. -/
theorem ctrl3_mutated_gslt_refused :
    ∃ (Γ : Ctx (mm0Sig mutatedAlphaTheory)) (env : VarEnv (mm0Sig mutatedAlphaTheory) Γ)
      (B : Frame (mm0Sig mutatedAlphaTheory)) (regMap : RegMap mutatedAlphaTheory B)
      (hd : MM0Head mutatedAlphaTheory)
      (t : Mettapedia.OSLF.Binding.Term (signature (mm0Sig mutatedAlphaTheory) B.arity) Γ hd.val),
      CtxReading mutatedAlphaTheory [] Γ env B regMap ∧
      RegBijective mutatedAlphaTheory B regMap ∧
      hd.val.val = claimSortIdx ∧
      ReadsTerm regMap env ctrl3AlphaClaim hd.val t ∧
      ¬ (mm0Presentation mutatedAlphaTheory).Holds (B := B) ⟨hd, Γ, .cons t .nil⟩ := by
  have hwf0 : Context.WellFormed mutatedAlphaTheory.sortSignature [] := .nil []
  have hg0 : GroundRegular [] := fun _ h => by cases h
  obtain ⟨Γ, env, B, regMap, _, hregF, hcr⟩ := ctxReading_of_wf hwf0
  have hbij := regBijective_of_ctxRegularFrame hregF
  have hbase : Preterm.HasType mutatedAlphaTheory.termSignature [] (.term baseTermIdx) [] levelSortIdx :=
    .term mutatedAlpha_profile.2.1
  have huniv : Preterm.HasType mutatedAlphaTheory.termSignature [] ctrl2UnivBase [] exprSortIdx :=
    hasType_applyArgs_of_fits mutatedAlpha_profile.2.2.1 (.cons (.regular hbase) .nil)
  have hty : Preterm.HasType mutatedAlphaTheory.termSignature [] ctrl3AlphaClaim [] claimSortIdx :=
    hasType_applyArgs_of_fits mutatedAlpha_profile.2.2.2.1 (.cons (.regular huniv) (.cons (.regular huniv) .nil))
  obtain ⟨ms, t, hms, hread⟩ := ReadsTerm.of_hasType mutatedAlphaTheory_tableWF hwf0 hcr hty
  let hd : MM0Head mutatedAlphaTheory := ⟨ms, ⟨{ strict := true, provable := true },
    hms.symm ▸ mutatedAlpha_profile.1, rfl⟩⟩
  refine ⟨Γ, env, B, regMap, hd, t, hcr, hbij, hms, hread, ?_⟩
  intro hholds
  have hda : DerivesAlpha mutatedAlphaTheory [] [] ctrl3AlphaClaim :=
    (derivesAlpha_nil_iff_holds mutatedAlphaTheory_tableWF mutatedAlphaTheory_binderSortsNonFree
      hwf0 hg0 hcr hbij (hms.symm ▸ hty) hread).mpr hholds
  -- Invariant: in `mutatedAlphaTheory` with `hyps = []`, no provable `mkAlpha a b` has `headTermIdx a = some univTermIdx`.
  have hinv : ∀ {ctx c}, DerivesAlpha mutatedAlphaTheory ctx [] c →
      ∀ a b, c = mkAlpha a b → headTermIdx a ≠ some univTermIdx := by
    intro ctx c hd
    refine @DerivesAlpha.rec mutatedAlphaTheory
      (motive_1 := fun _ hs c _ => hs = [] → ∀ a b, c = mkAlpha a b → headTermIdx a ≠ some univTermIdx)
      (motive_2 := fun _ hs es _ => hs = [] → ∀ c ∈ es, ∀ a b, c = mkAlpha a b → headTermIdx a ≠ some univTermIdx)
      ?_ ?_ ?_ ?_ ?_ ?_ _ _ _ hd rfl
    · intro _ _ _ hm hnil; subst hnil; cases hm
    · intro _ _ index decl args inst hsig hinst _ ih hnil a b heq
      subst hnil
      have hprems := ih rfl
      have hall := List.all_eq_true.mp mutatedAlpha_profile.2.2.2.2 (index, decl) (list_lookup_mem hsig)
      simp only [Bool.and_eq_true] at hall
      cases hht : headTermIdx decl.conclusion with
      | none => rw [hht] at hall; simp at hall
      | some tid =>
          have h1 := headTermIdx_subst hinst.conclusion hht
          rw [heq, mkAlpha, headTermIdx_applyArgs] at h1
          cases h1
          have hrange : 74 ≤ index ∧ index ≤ 80 := by
            have h2 := hall.2
            simp only [hht, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at h2
            exact h2
          have hlen := List.Forall₂.length_eq hinst.admissible.1
          rcases (show index = 74 ∨ index = 75 ∨ index = 76 ∨ index = 77 ∨ index = 78 ∨ index = 79 ∨ index = 80 by omega)
            with rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.1
            rcases args with _ | ⟨u, _ | _⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkApp u u) (mkApp u u)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkApp, headTermIdx_applyArgs]; simp [appTermIdx, univTermIdx]
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.1
            rcases args with _ | ⟨u, _ | ⟨v, _ | ⟨w, _ | _⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha u w) rfl
            have hhypsEq := substituteList_of_eval hinst.hypotheses (rs := [mkAlpha u v, mkAlpha v w]) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1]
            exact hprems _ (by rw [hhypsEq]; exact List.mem_cons_self) u v rfl
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.2.1
            rcases args with _ | ⟨f, _ | ⟨g, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkApp f u) (mkApp g v)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkApp, headTermIdx_applyArgs]; simp [appTermIdx, univTermIdx]
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.2.2.1
            rcases args with _ | ⟨x, _ | ⟨A, _ | ⟨B, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkLam x A u) (mkLam x B v)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkLam, headTermIdx_applyArgs]; simp [lamTermIdx, univTermIdx]
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.2.2.2.1
            rcases args with _ | ⟨x, _ | ⟨A, _ | ⟨B, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkPi x A u) (mkPi x B v)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkPi, headTermIdx_applyArgs]; simp [piTermIdx, univTermIdx]
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.2.2.2.2.1
            rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨A, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkLam x A u) (mkLam y A v)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkLam, headTermIdx_applyArgs]; simp [lamTermIdx, univTermIdx]
          · cases hsig.symm.trans mutatedAlpha_ax_bundle.2.2.2.2.2.2
            rcases args with _ | ⟨x, _ | ⟨y, _ | ⟨A, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩ <;> simp at hlen
            have hc := substitutes_of_eval hinst.conclusion (r := mkAlpha (mkPi x A u) (mkPi y A v)) rfl
            rw [heq] at hc
            have hargs := (applyArgs_term_inj hc).2; simp at hargs
            rw [hargs.1, mkPi, headTermIdx_applyArgs]; simp [piTermIdx, univTermIdx]
    · intro ctx' _ e₁ e₂ hα _ ih hnil a₂ b₂ heq2
      subst hnil; subst heq2
      generalize heq : mkAlpha a₂ b₂ = e at hα
      cases hα with
      | bvar => simp [mkAlpha, Preterm.applyArgs] at heq
      | rvar => simp [mkAlpha, Preterm.applyArgs] at heq
      | @term _ tid td args₁ args₂ hsig hl1 hl2 _ hreg =>
          have hinj := applyArgs_term_inj heq
          rcases hinj with ⟨rfl, rfl⟩
          rw [mutatedAlpha_profile.2.2.2.1] at hsig; cases hsig
          rcases args₁ with _ | ⟨a₁, _ | ⟨b₁, _ | _⟩⟩ <;> simp at hl1
          have hαa : AlphaEqUnder mutatedAlphaTheory ctx' [] a₁ a₂ := by
            simpa using hreg 0 exprSortIdx ∅ a₁ a₂ [] rfl rfl rfl (by simp [boundDeps_empty, extractBoundPairs])
          have hheadEq : headTermIdx a₁ = headTermIdx a₂ := by
            cases hαa with
            | bvar => rfl
            | rvar => rfl
            | term _ _ _ _ _ => rw [headTermIdx_applyArgs, headTermIdx_applyArgs]
          rw [← hheadEq]
          exact ih rfl a₁ b₁ rfl
    · intro _ _ _ _ _ _ _ ih hnil a b heq
      exact ih hnil a b heq
    · intro _ _ _ _ hm; cases hm
    · intro _ _ _ _ _ _ ih1 ih2 hnil x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ih1 hnil
      · exact ih2 hnil x hx'
  exact hinv hda ctrl2UnivBase ctrl2UnivBase rfl (by rw [ctrl2UnivBase, mkUniv, headTermIdx_applyArgs])

/-! ## Control #4: Mutated `LeanLogic.module` copies through the real module frontend -/

set_option linter.dupNamespace false in
#mutated_lean_logic_module "../../../../../../metta/gslt/module/LeanLogic.module"

open Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource in
/-- **Control #4a**: swapping `Beta`'s two premises in an in-memory copy of `LeanLogic.module`
still elaborates through `Judgments.splitFile`/`Commands.elabModuleFile` and passes `core?`,
yet produces a strictly different `rules?` list than the real `LeanLogic.module`. -/
theorem ctrl4_mutated_beta_rules_ne :
    (core? MutatedBeta.LeanLogic.module MutatedBeta.LeanLogic.judgments).isSome = true ∧
    rules? (core? MutatedBeta.LeanLogic.module MutatedBeta.LeanLogic.judgments) ≠
      rules? source := by
  constructor
  · decide +kernel
  · rw [source_read]
    decide +kernel

open Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource in
/-- **Control #4b**: removing `Formation { Expr : eq; }` from an in-memory copy of
`LeanLogic.module` is refused by `LeanLogicSource.rules?` (`= none`). -/
theorem ctrl4_missing_formation_refused :
    (core? MutatedNoForm.LeanLogic.module MutatedNoForm.LeanLogic.judgments).isSome = true ∧
    rules? (core? MutatedNoForm.LeanLogic.module MutatedNoForm.LeanLogic.judgments) = none := by
  decide +kernel

end

end Mettapedia.Languages.MM0.LeanLogic.GSLTControls
