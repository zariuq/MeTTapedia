module

public import Mathlib.Data.Fintype.Card
public import Mettapedia.GSLT.LanguageDef.CalculusLanguageDef
public import Mettapedia.GSLT.LanguageDef.CertificateGSLTAmbient
public import Mettapedia.Logic.SaturatedModels.OrderedTRSModel

/-!
# Higher-Order GSLT Form of the Finite-Bijectivity Proof Calculus

This module packages our general finite-carrier bijectivity proof calculus
(`FiniteBijectivityCalculus.lean`) directly as a validated `CalculusLanguageDef`
and its denoted `GSLT` (`CalculusLanguageDef.toGSLTOfEquationFree`), matching
the executable higher-order GSLT -> Transform module
`Mettapedia/metta/saturated_models/gslt/FiniteBijectivity.module`.

Key features (no flattened first-order workarounds):
- 1-hole term contexts are native locally-nameless binders `.lambda none body`
  (metavariables declared at depth `1` in `RuleSchema`).
- Instantiation uses native explicit substitution `.subst (.fvar "S") (.fvar "u")`.
- `rFinEq1Rotate` is the single general finite-carrier rotation schema over
  arbitrary depth-1 context binders `F, G`.
- `stamp477GSLT_derivation_sound` proves full semantic soundness: every
  `Derivation` in the GSLT is semantically valid in every finite nonempty magma
  satisfying the input axiom, so deriving `NoFiniteModel` proves no finite
  model exists.
- `stamp477Derivation` exhibits the actual proof-relevant `Derivation` for
  STAMP `477_1426`, verified both by `checkRaw` and by GSLT reduction
  `stamp477Theory.MultiStep (Sum.inr [jNoFiniteModel]) (Sum.inr [])`.
-/

@[expose] public section

namespace Mettapedia.Logic.SaturatedModels.ProofCalculusGSLT

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.InferenceExtension
open Mettapedia.GSLT.LanguageDef.InferenceChecker
open Mettapedia.GSLT.LanguageDef.CalculusLanguageDef
open Mettapedia.GSLT.LanguageDef.TotalGSLT
open Mettapedia.OSLF.MeTTaIL.Syntax

/-! ## 1. Object Language with Native Higher-Order Context Binders -/

def termType : TypeDecl := TypeDecl.plain "Term"
def ctxType : TypeDecl := TypeDecl.plain "Ctx"
def pairType : TypeDecl := TypeDecl.plain "Pair"

def constARule : GrammarRule :=
  { label := "A", category := "Term", params := [], syntaxPattern := [] }

def mulRule : GrammarRule :=
  { label := "M", category := "Term",
    params := [TermParam.simple "left" (.base "Term"),
               TermParam.simple "right" (.base "Term")],
    syntaxPattern := [] }

def lamRule : GrammarRule :=
  { label := "Lam", category := "Ctx",
    params := [TermParam.abstraction "x" (.arrow (.base "Term") (.base "Term"))],
    syntaxPattern := [] }

def eqPairRule : GrammarRule :=
  { label := "EqPair", category := "Pair",
    params := [TermParam.simple "lhs" (.base "Term"),
               TermParam.simple "rhs" (.base "Term")],
    syntaxPattern := [] }

def magmaTermLang : LanguageDef :=
  { name := "finite-bijectivity-magma-lang"
    types := [termType, ctxType, pairType]
    terms := [constARule, mulRule, lamRule, eqPairRule]
    equations := []
    rewrites := [] }

/-! ## 2. Pattern Constructors & Judgments -/

abbrev pA : Pattern := .apply "A" []
abbrev pM (x y : Pattern) : Pattern := .apply "M" [x, y]
abbrev pLam (body : Pattern) : Pattern := .apply "Lam" [.lambda none body]
abbrev pEqPair (s t : Pattern) : Pattern := .apply "EqPair" [s, t]

abbrev jComp1 (f g fg : Pattern) : Pattern := .apply "Comp1" [f, g, fg]
abbrev jFinEq1 (body : Pattern) : Pattern := .apply "FinEq1" [body]
abbrev jFinEq (s t : Pattern) : Pattern := .apply "FinEq" [s, t]
abbrev jGoalNeq (s t : Pattern) : Pattern := .apply "GoalNeq" [s, t]
abbrev jNoFiniteModel : Pattern := .apply "NoFiniteModel" []

/-! ## 3. General Higher-Order Finite-Bijectivity Rules -/

def rCompVar : RuleSchema :=
  { id := ⟨"comp-var"⟩
    metavariables := [("G", 1)]
    premises := []
    conclusion := jComp1 (pLam (.bvar 0)) (pLam (.fvar "G")) (pLam (.fvar "G")) }

def rCompConstA : RuleSchema :=
  { id := ⟨"comp-constA"⟩
    metavariables := [("G", 1)]
    premises := []
    conclusion := jComp1 (pLam pA) (pLam (.fvar "G")) (pLam pA) }

def rCompMul : RuleSchema :=
  { id := ⟨"comp-mul"⟩
    metavariables := [("F1", 1), ("F2", 1), ("G", 1), ("R1", 1), ("R2", 1)]
    premises :=
      [ jComp1 (pLam (.fvar "F1")) (pLam (.fvar "G")) (pLam (.fvar "R1")),
        jComp1 (pLam (.fvar "F2")) (pLam (.fvar "G")) (pLam (.fvar "R2")) ]
    conclusion :=
      jComp1 (pLam (pM (.fvar "F1") (.fvar "F2"))) (pLam (.fvar "G"))
             (pLam (pM (.fvar "R1") (.fvar "R2"))) }

def rFinEq1Refl : RuleSchema :=
  { id := ⟨"fineq1-refl"⟩
    metavariables := [("S", 1)]
    premises := []
    conclusion := jFinEq1 (.lambda none (pEqPair (.fvar "S") (.fvar "S"))) }

def rFinEq1Symm : RuleSchema :=
  { id := ⟨"fineq1-symm"⟩
    metavariables := [("S", 1), ("T", 1)]
    premises := [jFinEq1 (.lambda none (pEqPair (.fvar "S") (.fvar "T")))]
    conclusion := jFinEq1 (.lambda none (pEqPair (.fvar "T") (.fvar "S"))) }

def rFinEq1Trans : RuleSchema :=
  { id := ⟨"fineq1-trans"⟩
    metavariables := [("S", 1), ("Mid", 1), ("T", 1)]
    premises :=
      [ jFinEq1 (.lambda none (pEqPair (.fvar "S") (.fvar "Mid"))),
        jFinEq1 (.lambda none (pEqPair (.fvar "Mid") (.fvar "T"))) ]
    conclusion := jFinEq1 (.lambda none (pEqPair (.fvar "S") (.fvar "T"))) }

/-- General finite-carrier rotation schema over arbitrary native depth-1 binders `F, G`:
    if `F ∘ G = FG`, `G ∘ F = GF`, and `∀ x, FG(x) = x`, then `∀ x, GF(x) = x`
    in every finite nonempty model! -/
def rFinEq1Rotate : RuleSchema :=
  { id := ⟨"fineq1-rotate"⟩
    metavariables := [("F", 1), ("G", 1), ("FG", 1), ("GF", 1)]
    premises :=
      [ jComp1 (pLam (.fvar "F")) (pLam (.fvar "G")) (pLam (.fvar "FG")),
        jComp1 (pLam (.fvar "G")) (pLam (.fvar "F")) (pLam (.fvar "GF")),
        jFinEq1 (.lambda none (pEqPair (.fvar "FG") (.bvar 0))) ]
    conclusion := jFinEq1 (.lambda none (pEqPair (.fvar "GF") (.bvar 0))) }

/-- Instantiate a universally quantified 1-variable equality via native `.subst`. -/
def rFinEq1Inst : RuleSchema :=
  { id := ⟨"fineq1-inst"⟩
    metavariables := [("S", 1), ("T", 1), ("u", 0)]
    premises := [jFinEq1 (.lambda none (pEqPair (.fvar "S") (.fvar "T")))]
    conclusion := jFinEq (.subst (.fvar "S") (.fvar "u")) (.subst (.fvar "T") (.fvar "u")) }

def rFinEqSymm : RuleSchema :=
  { id := ⟨"fineq-symm"⟩
    metavariables := [("s", 0), ("t", 0)]
    premises := [jFinEq (.fvar "s") (.fvar "t")]
    conclusion := jFinEq (.fvar "t") (.fvar "s") }

def rFinEqTrans : RuleSchema :=
  { id := ⟨"fineq-trans"⟩
    metavariables := [("s", 0), ("m", 0), ("t", 0)]
    premises := [jFinEq (.fvar "s") (.fvar "m"), jFinEq (.fvar "m") (.fvar "t")]
    conclusion := jFinEq (.fvar "s") (.fvar "t") }

def rRefute : RuleSchema :=
  { id := ⟨"refute"⟩
    metavariables := [("s", 0), ("t", 0)]
    premises := [jFinEq (.fvar "s") (.fvar "t"), jGoalNeq (.fvar "s") (.fvar "t")]
    conclusion := jNoFiniteModel }

def baseJudgments : List JudgmentDecl :=
  [ { head := "Comp1", arity := 3 },
    { head := "FinEq1", arity := 1 },
    { head := "FinEq", arity := 2 },
    { head := "GoalNeq", arity := 2 },
    { head := "NoFiniteModel", arity := 0 } ]

def baseRules : List RuleSchema :=
  [ rCompVar, rCompConstA, rCompMul,
    rFinEq1Refl, rFinEq1Symm, rFinEq1Trans, rFinEq1Rotate, rFinEq1Inst,
    rFinEqSymm, rFinEqTrans, rRefute ]

/-! ## 4. STAMP `477_1426` Theory Extension as a Validated `CalculusLanguageDef` -/

/-- STAMP 477 axiom (specialized at `Y = A`, universally quantified in `X = bvar 0`):
    `∀ x, x = m(a, m(x, m(a, m(a, a))))`. -/
def p477Rhs : Pattern :=
  pM pA (pM (.bvar 0) (pM pA (pM pA pA)))

def p477F : Pattern := pM pA (.bvar 0)
def p477G : Pattern := pM (.bvar 0) (pM pA (pM pA pA))
def p477GF : Pattern := pM (pM pA (.bvar 0)) (pM pA (pM pA pA))

def rAx477Open : RuleSchema :=
  { id := ⟨"ax-477-open"⟩
    metavariables := []
    premises := []
    conclusion := jFinEq1 (.lambda none (pEqPair (.bvar 0) p477Rhs)) }

def rGoal477 : RuleSchema :=
  { id := ⟨"goal-477"⟩
    metavariables := []
    premises := []
    conclusion := jGoalNeq (.subst p477GF pA) (.subst (.bvar 0) pA) }

def stamp477GSLT : CalculusLanguageDef where
  toLanguageDef := magmaTermLang
  judgments := baseJudgments
  rules := baseRules ++ [rAx477Open, rGoal477]

private theorem magmaTermLang_validate :
    magmaTermLang.validate = [] := by
  apply LanguageDef.validate_eq_nil_of_constructorOnly <;>
    simp [magmaTermLang, termType, ctxType, pairType,
      constARule, mulRule, lamRule, eqPairRule,
      LanguageDef.typeNames, TypeDecl.plain, TermParam.typeExpr, TermParam.abstraction,
      TypeExpr.baseNames]

theorem stamp477GSLT_admitted : stamp477GSLT.isAdmitted = true := by
  unfold CalculusLanguageDef.isAdmitted CalculusLanguageDef.isValid
    CalculusLanguageDef.hasValidLocalRules
  rw [show stamp477GSLT.toLanguageDef.validate = [] from magmaTermLang_validate]
  simp [stamp477GSLT, magmaTermLang, baseJudgments, baseRules,
    constARule, mulRule, lamRule, eqPairRule,
    rCompVar, rCompConstA, rCompMul,
    rFinEq1Refl, rFinEq1Symm, rFinEq1Trans, rFinEq1Rotate, rFinEq1Inst,
    rFinEqSymm, rFinEqTrans, rRefute, rAx477Open, rGoal477,
    pA, pM, pLam, pEqPair, p477Rhs, p477GF,
    jComp1, jFinEq1, jFinEq, jGoalNeq, jNoFiniteModel,
    CalculusLanguageDef.ruleIds, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.conversionDeclarationValid,
    CalculusLanguageDef.lookupJudgment?, RuleSchema.isValidIn,
    RuleSchema.isLocallyValid, RuleSchema.metavariableNames,
    RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    CalculusLanguageDef.judgmentSchemaValid, fixedConstructorsValid,
    fixedConstructorListsValid, languageHasConstructorArity,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead]
  decide

def stamp477Validated : ValidatedCalculusLanguageDef :=
  stamp477GSLT.validated stamp477GSLT_admitted

theorem stamp477GSLT_eqFree : stamp477GSLT.toLanguageDef.isEquationFree = true := rfl

/-- The actual `GSLT` denoted by the validated `stamp477GSLT` proof calculus! -/
def stamp477Theory : GSLT :=
  stamp477GSLT.toGSLTOfEquationFree stamp477GSLT_admitted stamp477GSLT_eqFree

/-! ## 5. Full Semantic Soundness of `stamp477GSLT` on Every Finite Magma -/

section Soundness

variable {D : Type} (m : D → D → D) (a : D)

/-- Total evaluator for term `Pattern`s in a pointed magma `(D, m, a)` under a
    single bound variable `x : D` (with native `.subst` evaluated directly by
    function composition). -/
def evalPat (x : D) : Pattern → D
  | .bvar 0 => x
  | .apply "A" [] => a
  | .apply "M" [p, q] => m (evalPat x p) (evalPat x q)
  | .subst body repl => evalPat (evalPat x repl) body
  | _ => a

/-- Semantic meaning of every judgment of `stamp477GSLT` in a magma `(D, m, a)`. -/
def semJudgment : Pattern → Prop
  | .apply "Comp1" [.apply "Lam" [.lambda none F],
                    .apply "Lam" [.lambda none G],
                    .apply "Lam" [.lambda none FG]] =>
      ∀ x : D, evalPat m a (evalPat m a x G) F = evalPat m a x FG
  | .apply "FinEq1" [.lambda none (.apply "EqPair" [S, T])] =>
      ∀ x : D, evalPat m a x S = evalPat m a x T
  | .apply "FinEq" [s, t] =>
      evalPat m a a s = evalPat m a a t
  | .apply "GoalNeq" [s, t] =>
      evalPat m a a s ≠ evalPat m a a t
  | .apply "NoFiniteModel" [] => False
  | _ => True

private lemma finite_rotate_total [Finite D] (f g : D → D)
    (hfg : ∀ x : D, f (g x) = x) :
    ∀ x : D, g (f x) = x := by
  have hg_inj : Function.Injective g := Function.LeftInverse.injective hfg
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  intro x
  obtain ⟨y, rfl⟩ := hg_surj x
  rw [hfg y]

/-- Soundness of every rule application in `stamp477GSLT` on any finite magma
    satisfying STAMP `477_1426`. -/
theorem stamp477GSLT_rule_sound [Finite D]
    (hAx : ∀ x y : D, x = m y (m x (m y (m y y))))
    (hGoal : m (m a a) (m a (m a a)) ≠ a)
    {inst : RuleInstance} {premises : List Pattern} {conclusion : Pattern}
    (happ : RuleApplication stamp477Validated inst premises conclusion)
    (hprem : ∀ p ∈ premises, semJudgment m a p) :
    semJudgment m a conclusion := by
  rcases inst with ⟨rid, args⟩
  have hinst := (instantiateRule?_eq_some_iff_application).mpr happ
  unfold instantiateRule? at hinst
  simp only [stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
    baseRules, CalculusLanguageDef.lookupRule?, List.cons_append, List.nil_append,
    rCompVar, rCompConstA, rCompMul,
    rFinEq1Refl, rFinEq1Symm, rFinEq1Trans, rFinEq1Rotate, rFinEq1Inst,
    rFinEqSymm, rFinEqTrans, rRefute, rAx477Open, rGoal477] at hinst
  by_cases h1 : rid = ⟨"comp-var"⟩
  · subst h1
    rcases args with _ | ⟨G, _ | _⟩ <;>
      simp [argumentsValidAt, RuleSchema.sideConditionsHold,
        instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
        lookupArgumentAt?, jComp1, pLam] at hinst
    rcases hinst with ⟨_, rfl, rfl⟩
    intro x; rfl
  · rw [List.find?_cons, decide_eq_false (Ne.symm h1)] at hinst
    by_cases h2 : rid = ⟨"comp-constA"⟩
    · subst h2
      rcases args with _ | ⟨G, _ | _⟩ <;>
        simp [argumentsValidAt, RuleSchema.sideConditionsHold,
          instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
          lookupArgumentAt?, jComp1, pLam, pA] at hinst
      rcases hinst with ⟨_, rfl, rfl⟩
      intro x; rfl
    · rw [List.find?_cons, decide_eq_false (Ne.symm h2)] at hinst
      by_cases h3 : rid = ⟨"comp-mul"⟩
      · subst h3
        rcases args with _ | ⟨F1, _ | ⟨F2, _ | ⟨G, _ | ⟨R1, _ | ⟨R2, _ | _⟩⟩⟩⟩⟩ <;>
          simp [argumentsValidAt, RuleSchema.sideConditionsHold,
            instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
            lookupArgumentAt?, jComp1, pLam, pM] at hinst
        rcases hinst with ⟨_, rfl, rfl⟩
        have hP1 := hprem (jComp1 (pLam F1) (pLam G) (pLam R1)) (by simp)
        have hP2 := hprem (jComp1 (pLam F2) (pLam G) (pLam R2)) (by simp)
        intro x
        simp only [evalPat, hP1 x, hP2 x]
      · rw [List.find?_cons, decide_eq_false (Ne.symm h3)] at hinst
        by_cases h4 : rid = ⟨"fineq1-refl"⟩
        · subst h4
          rcases args with _ | ⟨S, _ | _⟩ <;>
            simp [argumentsValidAt, RuleSchema.sideConditionsHold,
              instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
              lookupArgumentAt?, jFinEq1, pEqPair] at hinst
          rcases hinst with ⟨_, rfl, rfl⟩
          intro x; rfl
        · rw [List.find?_cons, decide_eq_false (Ne.symm h4)] at hinst
          by_cases h5 : rid = ⟨"fineq1-symm"⟩
          · subst h5
            rcases args with _ | ⟨S, _ | ⟨T, _ | _⟩⟩ <;>
              simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                lookupArgumentAt?, jFinEq1, pEqPair] at hinst
            rcases hinst with ⟨_, rfl, rfl⟩
            have hP := hprem (jFinEq1 (.lambda none (pEqPair S T))) (by simp)
            intro x; exact (hP x).symm
          · rw [List.find?_cons, decide_eq_false (Ne.symm h5)] at hinst
            by_cases h6 : rid = ⟨"fineq1-trans"⟩
            · subst h6
              rcases args with _ | ⟨S, _ | ⟨Mid, _ | ⟨T, _ | _⟩⟩⟩ <;>
                simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                  instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                  lookupArgumentAt?, jFinEq1, pEqPair] at hinst
              rcases hinst with ⟨_, rfl, rfl⟩
              have hP1 := hprem (jFinEq1 (.lambda none (pEqPair S Mid))) (by simp)
              have hP2 := hprem (jFinEq1 (.lambda none (pEqPair Mid T))) (by simp)
              intro x; exact (hP1 x).trans (hP2 x)
            · rw [List.find?_cons, decide_eq_false (Ne.symm h6)] at hinst
              by_cases h7 : rid = ⟨"fineq1-rotate"⟩
              · subst h7
                rcases args with _ | ⟨F, _ | ⟨G, _ | ⟨FG, _ | ⟨GF, _ | _⟩⟩⟩⟩ <;>
                  simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                    instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                    lookupArgumentAt?, jComp1, jFinEq1, pLam, pEqPair] at hinst
                rcases hinst with ⟨_, rfl, rfl⟩
                have hCompFG : ∀ x : D, evalPat m a (evalPat m a x G) F = evalPat m a x FG :=
                  hprem (jComp1 (pLam F) (pLam G) (pLam FG)) (by simp)
                have hCompGF : ∀ x : D, evalPat m a (evalPat m a x F) G = evalPat m a x GF :=
                  hprem (jComp1 (pLam G) (pLam F) (pLam GF)) (by simp)
                have hEqFG : ∀ x : D, evalPat m a x FG = x :=
                  hprem (jFinEq1 (.lambda none (pEqPair FG (.bvar 0)))) (by simp)
                have hRot := finite_rotate_total (fun x => evalPat m a x F) (fun x => evalPat m a x G)
                  (fun x => (hCompFG x).trans (hEqFG x))
                intro x
                exact (hCompGF x).symm.trans (hRot x)
              · rw [List.find?_cons, decide_eq_false (Ne.symm h7)] at hinst
                by_cases h8 : rid = ⟨"fineq1-inst"⟩
                · subst h8
                  rcases args with _ | ⟨S, _ | ⟨T, _ | ⟨u, _ | _⟩⟩⟩ <;>
                    simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                      lookupArgumentAt?, jFinEq1, jFinEq, pEqPair] at hinst
                  rcases hinst with ⟨_, rfl, rfl⟩
                  have hP : ∀ x : D, evalPat m a x S = evalPat m a x T :=
                    hprem (jFinEq1 (.lambda none (pEqPair S T))) (by simp)
                  simp only [semJudgment, evalPat]
                  exact hP (evalPat m a a u)
                · rw [List.find?_cons, decide_eq_false (Ne.symm h8)] at hinst
                  by_cases h9 : rid = ⟨"fineq-symm"⟩
                  · subst h9
                    rcases args with _ | ⟨s, _ | ⟨t, _ | _⟩⟩ <;>
                      simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                        instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                        lookupArgumentAt?, jFinEq] at hinst
                    rcases hinst with ⟨_, rfl, rfl⟩
                    have hP : evalPat m a a s = evalPat m a a t :=
                      hprem (jFinEq s t) (by simp)
                    exact hP.symm
                  · rw [List.find?_cons, decide_eq_false (Ne.symm h9)] at hinst
                    by_cases h10 : rid = ⟨"fineq-trans"⟩
                    · subst h10
                      rcases args with _ | ⟨s, _ | ⟨mid, _ | ⟨t, _ | _⟩⟩⟩ <;>
                        simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                          instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                          lookupArgumentAt?, jFinEq] at hinst
                      rcases hinst with ⟨_, rfl, rfl⟩
                      have hP1 : evalPat m a a s = evalPat m a a mid :=
                        hprem (jFinEq s mid) (by simp)
                      have hP2 : evalPat m a a mid = evalPat m a a t :=
                        hprem (jFinEq mid t) (by simp)
                      exact hP1.trans hP2
                    · rw [List.find?_cons, decide_eq_false (Ne.symm h10)] at hinst
                      by_cases h11 : rid = ⟨"refute"⟩
                      · subst h11
                        rcases args with _ | ⟨s, _ | ⟨t, _ | _⟩⟩ <;>
                          simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                            instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                            lookupArgumentAt?, jFinEq, jGoalNeq, jNoFiniteModel] at hinst
                        rcases hinst with ⟨_, rfl, rfl⟩
                        have hEq : evalPat m a a s = evalPat m a a t :=
                          hprem (jFinEq s t) (by simp)
                        have hNeq : evalPat m a a s ≠ evalPat m a a t :=
                          hprem (jGoalNeq s t) (by simp)
                        exact hNeq hEq
                      · rw [List.find?_cons, decide_eq_false (Ne.symm h11)] at hinst
                        by_cases h12 : rid = ⟨"ax-477-open"⟩
                        · subst h12
                          rcases args with _ | _ <;>
                            simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                              instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                              jFinEq1, pEqPair, p477Rhs, pA, pM] at hinst
                          rcases hinst with ⟨rfl, rfl⟩
                          intro x
                          exact hAx x a
                        · rw [List.find?_cons, decide_eq_false (Ne.symm h12)] at hinst
                          by_cases h13 : rid = ⟨"goal-477"⟩
                          · subst h13
                            rcases args with _ | _ <;>
                              simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                                instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                                jGoalNeq, p477GF, pA, pM] at hinst
                            rcases hinst with ⟨rfl, rfl⟩
                            simp only [semJudgment, evalPat]
                            exact hGoal
                          · rw [List.find?_cons, decide_eq_false (Ne.symm h13)] at hinst
                            simp at hinst

mutual
theorem stamp477GSLT_derivation_sound [Finite D]
    (hAx : ∀ x y : D, x = m y (m x (m y (m y y))))
    (hGoal : m (m a a) (m a (m a a)) ≠ a) :
    ∀ {goal : Pattern}, Derivation stamp477Validated goal → semJudgment m a goal
  | _, .byRule _ happ children =>
      stamp477GSLT_rule_sound m a hAx hGoal happ
        (stamp477GSLT_derivationList_sound hAx hGoal children)
termination_by _ d => sizeOf d

theorem stamp477GSLT_derivationList_sound [Finite D]
    (hAx : ∀ x y : D, x = m y (m x (m y (m y y))))
    (hGoal : m (m a a) (m a (m a a)) ≠ a) :
    ∀ {goals : List Pattern}, DerivationList stamp477Validated goals →
      ∀ p ∈ goals, semJudgment m a p
  | [], .nil => fun _ hp => by cases hp
  | _ :: _, .cons hd tl =>
      List.forall_mem_cons.mpr
        ⟨stamp477GSLT_derivation_sound hAx hGoal hd,
         stamp477GSLT_derivationList_sound hAx hGoal tl⟩
termination_by _ ds => sizeOf ds
end

/-- **Main Semantic Soundness Theorem:** Any GSLT derivation of `NoFiniteModel`
    in `stamp477GSLT` rules out every finite magma satisfying STAMP `477_1426`. -/
theorem stamp477GSLT_sound_no_finite_model
    (hDer : Nonempty (Derivation stamp477Validated jNoFiniteModel))
    (D : Type) [Finite D] (m : D → D → D) (a : D)
    (hAx : ∀ x y : D, x = m y (m x (m y (m y y))))
    (hGoal : m (m a a) (m a (m a a)) ≠ a) : False := by
  rcases hDer with ⟨d⟩
  exact stamp477GSLT_derivation_sound m a hAx hGoal d

end Soundness

/-! ## 6. Concrete Proof-Relevant `Derivation`, `checkRaw` & GSLT Reduction for STAMP `477_1426` -/

def pAAA : Pattern := pM pA (pM pA pA)

theorem inst_comp_constA (G : Pattern) (hG : argumentValidAt 1 G = true) :
    RuleApplication stamp477Validated ⟨⟨"comp-constA"⟩, [G]⟩
      [] (jComp1 (pLam pA) (pLam G) (pLam pA)) := by
  apply (instantiateRule?_eq_some_iff_application).mp
  simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
    baseRules, CalculusLanguageDef.lookupRule?, rCompVar, rCompConstA,
    argumentsValidAt, hG, RuleSchema.sideConditionsHold,
    instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
    lookupArgumentAt?, jComp1, pLam, pA]

theorem inst_comp_var (G : Pattern) (hG : argumentValidAt 1 G = true) :
    RuleApplication stamp477Validated ⟨⟨"comp-var"⟩, [G]⟩
      [] (jComp1 (pLam (.bvar 0)) (pLam G) (pLam G)) := by
  apply (instantiateRule?_eq_some_iff_application).mp
  simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
    baseRules, CalculusLanguageDef.lookupRule?, rCompVar,
    argumentsValidAt, hG, RuleSchema.sideConditionsHold,
    instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
    lookupArgumentAt?, jComp1, pLam]

theorem inst_comp_mul (F1 F2 G R1 R2 : Pattern)
    (hF1 : argumentValidAt 1 F1 = true) (hF2 : argumentValidAt 1 F2 = true)
    (hG : argumentValidAt 1 G = true) (hR1 : argumentValidAt 1 R1 = true)
    (hR2 : argumentValidAt 1 R2 = true) :
    RuleApplication stamp477Validated ⟨⟨"comp-mul"⟩, [F1, F2, G, R1, R2]⟩
      [ jComp1 (pLam F1) (pLam G) (pLam R1),
        jComp1 (pLam F2) (pLam G) (pLam R2) ]
      (jComp1 (pLam (pM F1 F2)) (pLam G) (pLam (pM R1 R2))) := by
  apply (instantiateRule?_eq_some_iff_application).mp
  simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
    baseRules, CalculusLanguageDef.lookupRule?, rCompVar, rCompConstA, rCompMul,
    argumentsValidAt, hF1, hF2, hG, hR1, hR2, RuleSchema.sideConditionsHold,
    instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
    lookupArgumentAt?, jComp1, pLam, pM]

def derCompConstA (G : Pattern) (hG : argumentValidAt 1 G = true) :
    Derivation stamp477Validated (jComp1 (pLam pA) (pLam G) (pLam pA)) :=
  .byRule ⟨⟨"comp-constA"⟩, [G]⟩ (inst_comp_constA G hG) .nil

def derCompVar (G : Pattern) (hG : argumentValidAt 1 G = true) :
    Derivation stamp477Validated (jComp1 (pLam (.bvar 0)) (pLam G) (pLam G)) :=
  .byRule ⟨⟨"comp-var"⟩, [G]⟩ (inst_comp_var G hG) .nil

def derCompMul {F1 F2 G R1 R2 : Pattern}
    (hF1 : argumentValidAt 1 F1 = true) (hF2 : argumentValidAt 1 F2 = true)
    (hG : argumentValidAt 1 G = true) (hR1 : argumentValidAt 1 R1 = true)
    (hR2 : argumentValidAt 1 R2 = true)
    (d1 : Derivation stamp477Validated (jComp1 (pLam F1) (pLam G) (pLam R1)))
    (d2 : Derivation stamp477Validated (jComp1 (pLam F2) (pLam G) (pLam R2))) :
    Derivation stamp477Validated (jComp1 (pLam (pM F1 F2)) (pLam G) (pLam (pM R1 R2))) :=
  .byRule ⟨⟨"comp-mul"⟩, [F1, F2, G, R1, R2]⟩
    (inst_comp_mul F1 F2 G R1 R2 hF1 hF2 hG hR1 hR2)
    (.cons d1 (.cons d2 .nil))

theorem valid1_A : argumentValidAt 1 pA = true := by decide
theorem valid1_bvar0 : argumentValidAt 1 (.bvar 0) = true := by decide
theorem valid1_AA : argumentValidAt 1 (pM pA pA) = true := by decide
theorem valid1_AAA : argumentValidAt 1 pAAA = true := by decide
theorem valid1_F : argumentValidAt 1 p477F = true := by decide
theorem valid1_G : argumentValidAt 1 p477G = true := by decide
theorem valid1_Rhs : argumentValidAt 1 p477Rhs = true := by decide
theorem valid1_GF : argumentValidAt 1 p477GF = true := by decide

/-- Derivation of `F ∘ G = p477Rhs` (`m(a, m(x, m(a, m(a, a))))`). -/
def derComp477FG :
    Derivation stamp477Validated (jComp1 (pLam p477F) (pLam p477G) (pLam p477Rhs)) :=
  derCompMul valid1_A valid1_bvar0 valid1_G valid1_A valid1_G
    (derCompConstA p477G valid1_G)
    (derCompVar p477G valid1_G)

/-- Derivation of `G ∘ F = p477GF` (`m(m(a, x), m(a, m(a, a)))`). -/
def derComp477GF :
    Derivation stamp477Validated (jComp1 (pLam p477G) (pLam p477F) (pLam p477GF)) :=
  derCompMul valid1_bvar0 valid1_AAA valid1_F valid1_F valid1_AAA
    (derCompVar p477F valid1_F)
    (derCompMul valid1_A valid1_AA valid1_F valid1_A valid1_AA
      (derCompConstA p477F valid1_F)
      (derCompMul valid1_A valid1_A valid1_F valid1_A valid1_A
        (derCompConstA p477F valid1_F)
        (derCompConstA p477F valid1_F)))

/-- Concrete proof-relevant GSLT `Derivation` of `NoFiniteModel` for STAMP `477_1426`! -/
def stamp477Derivation : Derivation stamp477Validated jNoFiniteModel :=
  have hAxApp : RuleApplication stamp477Validated ⟨⟨"ax-477-open"⟩, []⟩
      [] (jFinEq1 (.lambda none (pEqPair (.bvar 0) p477Rhs))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm, rFinEq1Trans,
      rFinEq1Rotate, rFinEq1Inst, rFinEqSymm, rFinEqTrans, rRefute, rAx477Open,
      argumentsValidAt, RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      jFinEq1, pEqPair, p477Rhs, pA, pM]
  have hSymmApp : RuleApplication stamp477Validated ⟨⟨"fineq1-symm"⟩, [.bvar 0, p477Rhs]⟩
      [jFinEq1 (.lambda none (pEqPair (.bvar 0) p477Rhs))]
      (jFinEq1 (.lambda none (pEqPair p477Rhs (.bvar 0)))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm,
      argumentsValidAt, valid1_bvar0, valid1_Rhs, RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      lookupArgumentAt?, jFinEq1, pEqPair]
  have hRotApp : RuleApplication stamp477Validated ⟨⟨"fineq1-rotate"⟩, [p477F, p477G, p477Rhs, p477GF]⟩
      [ jComp1 (pLam p477F) (pLam p477G) (pLam p477Rhs),
        jComp1 (pLam p477G) (pLam p477F) (pLam p477GF),
        jFinEq1 (.lambda none (pEqPair p477Rhs (.bvar 0))) ]
      (jFinEq1 (.lambda none (pEqPair p477GF (.bvar 0)))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm, rFinEq1Trans, rFinEq1Rotate,
      argumentsValidAt, valid1_F, valid1_G, valid1_Rhs, valid1_GF,
      RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      lookupArgumentAt?, jComp1, jFinEq1, pLam, pEqPair]
  have hInstApp : RuleApplication stamp477Validated ⟨⟨"fineq1-inst"⟩, [p477GF, .bvar 0, pA]⟩
      [jFinEq1 (.lambda none (pEqPair p477GF (.bvar 0)))]
      (jFinEq (.subst p477GF pA) (.subst (.bvar 0) pA)) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm, rFinEq1Trans,
      rFinEq1Rotate, rFinEq1Inst,
      argumentsValidAt, argumentValidAt,
      Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      lookupArgumentAt?, jFinEq1, jFinEq, pEqPair, pA, p477GF, pM]
  have hGoalApp : RuleApplication stamp477Validated ⟨⟨"goal-477"⟩, []⟩
      [] (jGoalNeq (.subst p477GF pA) (.subst (.bvar 0) pA)) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm, rFinEq1Trans,
      rFinEq1Rotate, rFinEq1Inst, rFinEqSymm, rFinEqTrans, rRefute, rAx477Open, rGoal477,
      argumentsValidAt, RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      jGoalNeq, p477GF, pA, pM]
  have hRefuteApp : RuleApplication stamp477Validated
      ⟨⟨"refute"⟩, [.subst p477GF pA, .subst (.bvar 0) pA]⟩
      [ jFinEq (.subst p477GF pA) (.subst (.bvar 0) pA),
        jGoalNeq (.subst p477GF pA) (.subst (.bvar 0) pA) ]
      jNoFiniteModel := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, stamp477Validated, CalculusLanguageDef.validated, stamp477GSLT,
      baseRules, CalculusLanguageDef.lookupRule?,
      rCompVar, rCompConstA, rCompMul, rFinEq1Refl, rFinEq1Symm, rFinEq1Trans,
      rFinEq1Rotate, rFinEq1Inst, rFinEqSymm, rFinEqTrans, rRefute,
      argumentsValidAt, argumentValidAt,
      Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      lookupArgumentAt?, jFinEq, jGoalNeq, jNoFiniteModel, p477GF, pA, pM]
  let dAx : Derivation stamp477Validated (jFinEq1 (.lambda none (pEqPair (.bvar 0) p477Rhs))) :=
    .byRule ⟨⟨"ax-477-open"⟩, []⟩ hAxApp .nil
  let dSymm : Derivation stamp477Validated (jFinEq1 (.lambda none (pEqPair p477Rhs (.bvar 0)))) :=
    .byRule ⟨⟨"fineq1-symm"⟩, [.bvar 0, p477Rhs]⟩ hSymmApp (.cons dAx .nil)
  let dRot : Derivation stamp477Validated (jFinEq1 (.lambda none (pEqPair p477GF (.bvar 0)))) :=
    .byRule ⟨⟨"fineq1-rotate"⟩, [p477F, p477G, p477Rhs, p477GF]⟩ hRotApp
      (.cons derComp477FG (.cons derComp477GF (.cons dSymm .nil)))
  let dInst : Derivation stamp477Validated (jFinEq (.subst p477GF pA) (.subst (.bvar 0) pA)) :=
    .byRule ⟨⟨"fineq1-inst"⟩, [p477GF, .bvar 0, pA]⟩ hInstApp (.cons dRot .nil)
  let dGoal : Derivation stamp477Validated (jGoalNeq (.subst p477GF pA) (.subst (.bvar 0) pA)) :=
    .byRule ⟨⟨"goal-477"⟩, []⟩ hGoalApp .nil
  .byRule ⟨⟨"refute"⟩, [.subst p477GF pA, .subst (.bvar 0) pA]⟩ hRefuteApp
    (.cons dInst (.cons dGoal .nil))

/-- Executable GSLT checker acceptance on the erased raw proof tree! -/
theorem stamp477Derivation_checkRaw :
    checkRaw stamp477Validated jNoFiniteModel stamp477Derivation.erase = true :=
  checkRaw_erase stamp477Derivation

/-- **Derivability as GSLT Reduction:** `NoFiniteModel` reduces to `[]` inside
    the denoted GSLT `stamp477Theory`! -/
theorem stamp477Theory_reduces :
    stamp477Theory.MultiStep
      (Sum.inr (α := Pattern) [jNoFiniteModel])
      (Sum.inr (α := Pattern) []) :=
  (CalculusLanguageDef.toGSLT_derivability stamp477GSLT stamp477GSLT_admitted
    (ReductionRespectsEquations.of_equation_free stamp477GSLT_eqFree) [jNoFiniteModel]).mp
    ⟨.cons stamp477Derivation .nil⟩

/-- **End-to-End GSLT-Certified Finite Impossibility for STAMP `477_1426`:**
    proved strictly by combining `stamp477Derivation` with
    `stamp477GSLT_sound_no_finite_model`. -/
theorem stamp477_no_finite_model_via_gslt (D : Type) [Finite D]
    (m : D → D → D) (a : D)
    (hAx : ∀ x y : D, x = m y (m x (m y (m y y))))
    (hGoal : m (m a a) (m a (m a a)) ≠ a) : False :=
  stamp477GSLT_sound_no_finite_model ⟨stamp477Derivation⟩ D m a hAx hGoal

/-! ## 7. Higher-Order GSLT Form of the Ordered-Completion Ground-Joinability (`GJ`) Calculus
    Mirrors `Mettapedia/metta/saturated_models/gslt/OrderedCompletionGJ.module` as a second
    validated `CalculusLanguageDef` → `GSLT` (`reg1GJGSLT`, `reg1GJTheory`), with native
    depth-1 `.lambda none` universal quantification and scoped order/equality hypotheses
    (`GJUnderGt`, `GJUnderEq`, `GJSplit`, `GJStepL`, `GJStepR`)! -/

section OrderedCompletionGJGSLT

open Mettapedia.Logic.LP
open Mettapedia.Logic.LP.FirstOrderRewriting
open Mettapedia.Logic.SaturatedModels.Ordered
open _root_.Relation (ReflTransGen)

inductive Reg1Const where | a deriving DecidableEq
inductive Reg1Func where | m deriving DecidableEq

abbrev reg1Sig : LPSignature where
  constants := Reg1Const
  vars := ℕ
  relationSymbols := Empty
  relationArity := Empty.elim
  functionSymbols := Reg1Func
  functionArity := fun _ => 2

def reg1MulT (s t : Term reg1Sig) : Term reg1Sig := .app .m ![s, t]
def reg1MulG (s t : GroundTerm reg1Sig) : GroundTerm reg1Sig := .app .m ![s, t]

/-- Mandatory Regression 1 equation set: `{m(a, X) = m(X, a)}`. -/
def reg1Eq : Equation reg1Sig := ⟨reg1MulT (.const .a) (.var 0), reg1MulT (.var 0) (.const .a)⟩
def reg1EqSet : Set (Equation reg1Sig) := {reg1Eq}

/-- Evaluate a depth-1 pattern over `magmaTermLang` at a ground term `g : GroundTerm reg1Sig`. -/
def evalPatReg1 (g : GroundTerm reg1Sig) : Pattern → GroundTerm reg1Sig
  | .bvar 0 => g
  | .apply "A" [] => .const .a
  | .apply "M" [p1, p2] => reg1MulG (evalPatReg1 g p1) (evalPatReg1 g p2)
  | _ => .const .a

abbrev pTriple (u v w : Pattern) : Pattern := .apply "Triple" [u, v, w]
abbrev jGJAll1 (body : Pattern) : Pattern := .apply "GJAll1" [body]
abbrev jGJUnderGt (body : Pattern) : Pattern := .apply "GJUnderGt" [body]
abbrev jGJUnderEq (body : Pattern) : Pattern := .apply "GJUnderEq" [body]
abbrev jSymEq1 (body : Pattern) : Pattern := .apply "SymEq1" [body]
abbrev jOrdUnderGt (body : Pattern) : Pattern := .apply "OrdUnderGt" [body]

def rGJSplit : RuleSchema :=
  { id := ⟨"gj-split"⟩
    metavariables := [("U", 1), ("V", 1), ("S", 1), ("T", 1)]
    premises :=
      [ jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "S") (.fvar "T")))),
        jGJUnderEq (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "S") (.fvar "T")))),
        jGJUnderGt (.lambda none (pTriple (.fvar "V") (.fvar "U") (pEqPair (.fvar "S") (.fvar "T")))) ]
    conclusion := jGJAll1 (.lambda none (pEqPair (.fvar "S") (.fvar "T"))) }

def rGJReflGt : RuleSchema :=
  { id := ⟨"gj-refl-gt"⟩
    metavariables := [("U", 1), ("V", 1), ("T", 1)]
    premises := []
    conclusion := jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "T") (.fvar "T")))) }

def rGJStepLGt : RuleSchema :=
  { id := ⟨"gj-stepL-gt"⟩
    metavariables := [("U", 1), ("V", 1), ("L", 1), ("R", 1), ("T", 1)]
    premises :=
      [ jSymEq1 (.lambda none (pEqPair (.fvar "L") (.fvar "R"))),
        jOrdUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "L") (.fvar "R")))),
        jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "R") (.fvar "T")))) ]
    conclusion := jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "L") (.fvar "T")))) }

def rGJStepRGt : RuleSchema :=
  { id := ⟨"gj-stepR-gt"⟩
    metavariables := [("U", 1), ("V", 1), ("L", 1), ("R", 1), ("S", 1)]
    premises :=
      [ jSymEq1 (.lambda none (pEqPair (.fvar "L") (.fvar "R"))),
        jOrdUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "L") (.fvar "R")))),
        jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "S") (.fvar "R")))) ]
    conclusion := jGJUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V") (pEqPair (.fvar "S") (.fvar "L")))) }

def rGJEqSwapM : RuleSchema :=
  { id := ⟨"gj-eq-swap-m"⟩
    metavariables := [("U", 1), ("V", 1)]
    premises := []
    conclusion := jGJUnderEq (.lambda none (pTriple (.fvar "U") (.fvar "V")
      (pEqPair (pM (.fvar "U") (.fvar "V")) (pM (.fvar "V") (.fvar "U"))))) }

def rOrdLexSwap : RuleSchema :=
  { id := ⟨"ord-lex-swap"⟩
    metavariables := [("U", 1), ("V", 1)]
    premises := []
    conclusion := jOrdUnderGt (.lambda none (pTriple (.fvar "U") (.fvar "V")
      (pEqPair (pM (.fvar "U") (.fvar "V")) (pM (.fvar "V") (.fvar "U"))))) }

def rReg1SymFwd : RuleSchema :=
  { id := ⟨"reg1-sym-fwd"⟩
    metavariables := []
    premises := []
    conclusion := jSymEq1 (.lambda none (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))) }

def rReg1SymBwd : RuleSchema :=
  { id := ⟨"reg1-sym-bwd"⟩
    metavariables := []
    premises := []
    conclusion := jSymEq1 (.lambda none (pEqPair (pM (.bvar 0) pA) (pM pA (.bvar 0)))) }

def tripleType : TypeDecl := TypeDecl.plain "Triple"

def tripleRule : GrammarRule :=
  { label := "Triple", category := "Triple",
    params := [TermParam.simple "u" (.base "Term"),
               TermParam.simple "v" (.base "Term"),
               TermParam.simple "pair" (.base "Pair")],
    syntaxPattern := [] }

def reg1GJTermLang : LanguageDef :=
  { name := "ordered-completion-gj-lang"
    types := [termType, ctxType, pairType, tripleType]
    terms := [constARule, mulRule, lamRule, eqPairRule, tripleRule]
    equations := []
    rewrites := [] }

def reg1GJJudgments : List JudgmentDecl :=
  [ { head := "GJAll1", arity := 1 },
    { head := "GJUnderGt", arity := 1 },
    { head := "GJUnderEq", arity := 1 },
    { head := "SymEq1", arity := 1 },
    { head := "OrdUnderGt", arity := 1 } ]

def reg1GJRules : List RuleSchema :=
  [ rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt, rGJEqSwapM, rOrdLexSwap, rReg1SymFwd, rReg1SymBwd ]

def reg1GJGSLT : CalculusLanguageDef where
  toLanguageDef := reg1GJTermLang
  judgments := reg1GJJudgments
  rules := reg1GJRules

private theorem reg1GJTermLang_validate :
    reg1GJTermLang.validate = [] := by
  apply LanguageDef.validate_eq_nil_of_constructorOnly <;>
    simp [reg1GJTermLang, termType, ctxType, pairType, tripleType,
      constARule, mulRule, lamRule, eqPairRule, tripleRule,
      LanguageDef.typeNames, TypeDecl.plain, TermParam.typeExpr, TermParam.abstraction,
      TypeExpr.baseNames]

theorem reg1GJGSLT_admitted : reg1GJGSLT.isAdmitted = true := by
  unfold CalculusLanguageDef.isAdmitted CalculusLanguageDef.isValid
    CalculusLanguageDef.hasValidLocalRules
  rw [show reg1GJGSLT.toLanguageDef.validate = [] from reg1GJTermLang_validate]
  simp [reg1GJGSLT, reg1GJTermLang, reg1GJJudgments, reg1GJRules,
    constARule, mulRule, lamRule, eqPairRule, tripleRule,
    rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt, rGJEqSwapM, rOrdLexSwap, rReg1SymFwd, rReg1SymBwd,
    pA, pM, pEqPair, pTriple, jGJAll1, jGJUnderGt, jGJUnderEq, jSymEq1, jOrdUnderGt,
    CalculusLanguageDef.ruleIds, CalculusLanguageDef.judgmentSignatureValid,
    CalculusLanguageDef.judgmentHeads, CalculusLanguageDef.conversionDeclarationValid,
    CalculusLanguageDef.lookupJudgment?, RuleSchema.isValidIn,
    RuleSchema.isLocallyValid, RuleSchema.metavariableNames,
    RuleSchema.occurrences, RuleSchema.patterns,
    patternMetavariableOccurrencesAt, patternsMetavariableOccurrencesAt,
    patternHasNoCollectionRest, patternsHaveNoCollectionRest,
    CalculusLanguageDef.judgmentSchemaValid, fixedConstructorsValid,
    fixedConstructorListsValid, languageHasConstructorArity,
    Pattern.isWellScoped, Pattern.isWellScopedAt, Pattern.isWellScopedListAt,
    Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
    Pattern.zipHead, Pattern.mapHead, Pattern.evalHead]
  decide

def reg1GJValidated : ValidatedCalculusLanguageDef :=
  reg1GJGSLT.validated reg1GJGSLT_admitted

theorem reg1GJGSLT_eqFree : reg1GJGSLT.toLanguageDef.isEquationFree = true := rfl

def reg1GJTheory : GSLT :=
  reg1GJGSLT.toGSLTOfEquationFree reg1GJGSLT_admitted reg1GJGSLT_eqFree

/-- Semantic validity of any `OrderedCompletionGJ` judgment under a `TotalGroundOrder O`. -/
def gjJudgmentValid (O : TotalGroundOrder reg1Sig) : Pattern → Prop
  | .apply "GJAll1" [.lambda none (.apply "EqPair" [s, t])] =>
      ∀ g : GroundTerm reg1Sig, GroundOrderedJoin reg1EqSet O (evalPatReg1 g s) (evalPatReg1 g t)
  | .apply "GJUnderGt" [.lambda none (.apply "Triple" [u, v, .apply "EqPair" [s, t]])] =>
      ∀ g : GroundTerm reg1Sig, O.lt (evalPatReg1 g v) (evalPatReg1 g u) →
        GroundOrderedJoin reg1EqSet O (evalPatReg1 g s) (evalPatReg1 g t)
  | .apply "GJUnderEq" [.lambda none (.apply "Triple" [u, v, .apply "EqPair" [s, t]])] =>
      ∀ g : GroundTerm reg1Sig, evalPatReg1 g u = evalPatReg1 g v →
        GroundOrderedJoin reg1EqSet O (evalPatReg1 g s) (evalPatReg1 g t)
  | .apply "SymEq1" [.lambda none (.apply "EqPair" [l, r])] =>
      ∀ g : GroundTerm reg1Sig, ∃ eq ∈ symEqs reg1EqSet, ∃ γ : Grounding reg1Sig,
        evalPatReg1 g l = γ.groundTerm eq.left ∧ evalPatReg1 g r = γ.groundTerm eq.right
  | .apply "OrdUnderGt" [.lambda none (.apply "Triple" [u, v, .apply "EqPair" [l, r]])] =>
      ∀ g : GroundTerm reg1Sig, O.lt (evalPatReg1 g v) (evalPatReg1 g u) →
        O.lt (evalPatReg1 g r) (evalPatReg1 g l)
  | _ => True

private theorem gjJoin_stepL {O : TotalGroundOrder reg1Sig} {l r t : GroundTerm reg1Sig}
    (hstep : GroundOrderedStep reg1EqSet O l r)
    (hjoin : GroundOrderedJoin reg1EqSet O r t) :
    GroundOrderedJoin reg1EqSet O l t := by
  obtain ⟨w, hrl, htw⟩ := hjoin
  exact ⟨w, ReflTransGen.head hstep hrl, htw⟩

private theorem gjJoin_stepR {O : TotalGroundOrder reg1Sig} {s l r : GroundTerm reg1Sig}
    (hstep : GroundOrderedStep reg1EqSet O l r)
    (hjoin : GroundOrderedJoin reg1EqSet O s r) :
    GroundOrderedJoin reg1EqSet O s l := by
  obtain ⟨w, hsw, hrw⟩ := hjoin
  exact ⟨w, hsw, ReflTransGen.head hstep hrw⟩

/-- **Rule-Level Semantic Soundness of `reg1GJGSLT`**:
    Every rule application in `reg1GJGSLT` preserves `gjJudgmentValid O` for ANY
    `TotalGroundOrder O` with left-to-right lexicographic `m`-swap (`u > v → m(u, v) > m(v, u)`). -/
theorem reg1GJGSLT_rule_sound (O : TotalGroundOrder reg1Sig)
    (hLex : ∀ u v : GroundTerm reg1Sig, O.lt v u → O.lt (reg1MulG v u) (reg1MulG u v))
    {inst : RuleInstance} {premises : List Pattern} {conclusion : Pattern}
    (happ : RuleApplication reg1GJValidated inst premises conclusion)
    (hprem : ∀ p ∈ premises, gjJudgmentValid O p) :
    gjJudgmentValid O conclusion := by
  have hinst : instantiateRule? reg1GJValidated inst = some (premises, conclusion) :=
    (instantiateRule?_eq_some_iff_application).mpr happ
  rcases inst with ⟨rid, args⟩
  unfold instantiateRule? at hinst
  simp only [reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
    reg1GJRules, CalculusLanguageDef.lookupRule?,
    rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt, rGJEqSwapM, rOrdLexSwap, rReg1SymFwd, rReg1SymBwd] at hinst
  by_cases h1 : rid = ⟨"gj-split"⟩
  · subst h1
    rcases args with _ | ⟨u, _ | ⟨v, _ | ⟨s, _ | ⟨t, _ | _⟩⟩⟩⟩ <;>
      simp [argumentsValidAt, RuleSchema.sideConditionsHold,
        instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
        lookupArgumentAt?, jGJAll1, jGJUnderGt, jGJUnderEq, pTriple, pEqPair] at hinst
    rcases hinst with ⟨_, rfl, rfl⟩
    have hGt := hprem (jGJUnderGt (.lambda none (pTriple u v (pEqPair s t)))) (by simp)
    have hEq := hprem (jGJUnderEq (.lambda none (pTriple u v (pEqPair s t)))) (by simp)
    have hLt := hprem (jGJUnderGt (.lambda none (pTriple v u (pEqPair s t)))) (by simp)
    intro g
    rcases O.trich (evalPatReg1 g u) (evalPatReg1 g v) with heq | hlt | hgt
    · exact hEq g heq
    · exact hLt g hlt
    · exact hGt g hgt
  · rw [List.find?_cons, decide_eq_false (Ne.symm h1)] at hinst
    by_cases h2 : rid = ⟨"gj-refl-gt"⟩
    · subst h2
      rcases args with _ | ⟨u, _ | ⟨v, _ | ⟨t, _ | _⟩⟩⟩ <;>
        simp [argumentsValidAt, RuleSchema.sideConditionsHold,
          instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
          lookupArgumentAt?, jGJUnderGt, pTriple, pEqPair] at hinst
      rcases hinst with ⟨_, rfl, rfl⟩
      intro g _
      exact ⟨evalPatReg1 g t, .refl, .refl⟩
    · rw [List.find?_cons, decide_eq_false (Ne.symm h2)] at hinst
      by_cases h3 : rid = ⟨"gj-stepL-gt"⟩
      · subst h3
        rcases args with _ | ⟨u, _ | ⟨v, _ | ⟨l, _ | ⟨r, _ | ⟨t, _ | _⟩⟩⟩⟩⟩ <;>
          simp [argumentsValidAt, RuleSchema.sideConditionsHold,
            instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
            lookupArgumentAt?, jGJUnderGt, jSymEq1, jOrdUnderGt, pTriple, pEqPair] at hinst
        rcases hinst with ⟨_, rfl, rfl⟩
        have hSym := hprem (jSymEq1 (.lambda none (pEqPair l r))) (by simp)
        have hOrd := hprem (jOrdUnderGt (.lambda none (pTriple u v (pEqPair l r)))) (by simp)
        have hRest := hprem (jGJUnderGt (.lambda none (pTriple u v (pEqPair r t)))) (by simp)
        intro g hgt
        obtain ⟨eq, heq, γ, hl, hr⟩ := hSym g
        have hstep : GroundOrderedStep reg1EqSet O (evalPatReg1 g l) (evalPatReg1 g r) := by
          rw [hl, hr]
          exact GroundOrderedStep.root heq γ (by rw [← hl, ← hr]; exact hOrd g hgt)
        exact gjJoin_stepL hstep (hRest g hgt)
      · rw [List.find?_cons, decide_eq_false (Ne.symm h3)] at hinst
        by_cases h4 : rid = ⟨"gj-stepR-gt"⟩
        · subst h4
          rcases args with _ | ⟨u, _ | ⟨v, _ | ⟨l, _ | ⟨r, _ | ⟨s, _ | _⟩⟩⟩⟩⟩ <;>
            simp [argumentsValidAt, RuleSchema.sideConditionsHold,
              instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
              lookupArgumentAt?, jGJUnderGt, jSymEq1, jOrdUnderGt, pTriple, pEqPair] at hinst
          rcases hinst with ⟨_, rfl, rfl⟩
          have hSym := hprem (jSymEq1 (.lambda none (pEqPair l r))) (by simp)
          have hOrd := hprem (jOrdUnderGt (.lambda none (pTriple u v (pEqPair l r)))) (by simp)
          have hRest := hprem (jGJUnderGt (.lambda none (pTriple u v (pEqPair s r)))) (by simp)
          intro g hgt
          obtain ⟨eq, heq, γ, hl, hr⟩ := hSym g
          have hstep : GroundOrderedStep reg1EqSet O (evalPatReg1 g l) (evalPatReg1 g r) := by
            rw [hl, hr]
            exact GroundOrderedStep.root heq γ (by rw [← hl, ← hr]; exact hOrd g hgt)
          exact gjJoin_stepR hstep (hRest g hgt)
        · rw [List.find?_cons, decide_eq_false (Ne.symm h4)] at hinst
          by_cases h5 : rid = ⟨"gj-eq-swap-m"⟩
          · subst h5
            rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;>
              simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                lookupArgumentAt?, jGJUnderEq, pTriple, pEqPair, pM] at hinst
            rcases hinst with ⟨_, rfl, rfl⟩
            intro g heq
            simp only [evalPatReg1, heq]
            exact ⟨reg1MulG (evalPatReg1 g v) (evalPatReg1 g v), .refl, .refl⟩
          · rw [List.find?_cons, decide_eq_false (Ne.symm h5)] at hinst
            by_cases h6 : rid = ⟨"ord-lex-swap"⟩
            · subst h6
              rcases args with _ | ⟨u, _ | ⟨v, _ | _⟩⟩ <;>
                simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                  instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                  lookupArgumentAt?, jOrdUnderGt, pTriple, pEqPair, pM] at hinst
              rcases hinst with ⟨_, rfl, rfl⟩
              intro g hgt
              exact hLex (evalPatReg1 g u) (evalPatReg1 g v) hgt
            · rw [List.find?_cons, decide_eq_false (Ne.symm h6)] at hinst
              by_cases h7 : rid = ⟨"reg1-sym-fwd"⟩
              · subst h7
                rcases args with _ | _ <;>
                  simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                    instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                    jSymEq1, pEqPair, pM, pA] at hinst
                rcases hinst with ⟨rfl, rfl⟩
                intro g
                refine ⟨reg1Eq, Or.inl rfl, fun _ => g, ?_, ?_⟩
                · simp [evalPatReg1, reg1Eq, reg1MulT, reg1MulG, Grounding.groundTerm]
                  funext i; fin_cases i <;> rfl
                · simp [evalPatReg1, reg1Eq, reg1MulT, reg1MulG, Grounding.groundTerm]
                  funext i; fin_cases i <;> rfl
              · rw [List.find?_cons, decide_eq_false (Ne.symm h7)] at hinst
                by_cases h8 : rid = ⟨"reg1-sym-bwd"⟩
                · subst h8
                  rcases args with _ | _ <;>
                    simp [argumentsValidAt, RuleSchema.sideConditionsHold,
                      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
                      jSymEq1, pEqPair, pM, pA] at hinst
                  rcases hinst with ⟨rfl, rfl⟩
                  intro g
                  refine ⟨⟨reg1Eq.right, reg1Eq.left⟩, Or.inr rfl, fun _ => g, ?_, ?_⟩
                  · simp [evalPatReg1, reg1Eq, reg1MulT, reg1MulG, Grounding.groundTerm]
                    funext i; fin_cases i <;> rfl
                  · simp [evalPatReg1, reg1Eq, reg1MulT, reg1MulG, Grounding.groundTerm]
                    funext i; fin_cases i <;> rfl
                · rw [List.find?_cons, decide_eq_false (Ne.symm h8)] at hinst
                  simp at hinst

mutual
  /-- Full derivation soundness of `reg1GJGSLT` by mutual induction on `Derivation` / `DerivationList`. -/
  theorem reg1GJGSLT_derivation_sound (O : TotalGroundOrder reg1Sig)
      (hLex : ∀ u v : GroundTerm reg1Sig, O.lt v u → O.lt (reg1MulG v u) (reg1MulG u v))
      {j : Pattern} (d : Derivation reg1GJValidated j) :
      gjJudgmentValid O j := by
    cases d with
    | byRule inst happ sub =>
        exact reg1GJGSLT_rule_sound O hLex happ
          (reg1GJGSLT_derivationList_sound O hLex sub)

  theorem reg1GJGSLT_derivationList_sound (O : TotalGroundOrder reg1Sig)
      (hLex : ∀ u v : GroundTerm reg1Sig, O.lt v u → O.lt (reg1MulG v u) (reg1MulG u v))
      {js : List Pattern} (ds : DerivationList reg1GJValidated js) :
      ∀ j ∈ js, gjJudgmentValid O j := by
    cases ds with
    | nil => intro _ h; cases h
    | cons d rest =>
        exact List.forall_mem_cons.mpr
          ⟨reg1GJGSLT_derivation_sound O hLex d,
           reg1GJGSLT_derivationList_sound O hLex rest⟩
end

abbrev jGJReg1Goal : Pattern :=
  jGJAll1 (.lambda none (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))

/-- Concrete proof-relevant `GJSplit` derivation of `∀ g, GroundOrderedJoin (m a g) (m g a)`
    inside `reg1GJGSLT`! -/
def reg1GJDerivation : Derivation reg1GJValidated jGJReg1Goal := by
  have hSymFwd : RuleApplication reg1GJValidated ⟨⟨"reg1-sym-fwd"⟩, []⟩ []
      (jSymEq1 (.lambda none (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      rGJEqSwapM, rOrdLexSwap, rReg1SymFwd, argumentsValidAt, RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      jSymEq1, pEqPair, pM, pA]
  have hSymBwd : RuleApplication reg1GJValidated ⟨⟨"reg1-sym-bwd"⟩, []⟩ []
      (jSymEq1 (.lambda none (pEqPair (pM (.bvar 0) pA) (pM pA (.bvar 0))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      rGJEqSwapM, rOrdLexSwap, rReg1SymFwd, rReg1SymBwd, argumentsValidAt, RuleSchema.sideConditionsHold,
      instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?,
      jSymEq1, pEqPair, pM, pA]
  have hOrd1 : RuleApplication reg1GJValidated ⟨⟨"ord-lex-swap"⟩, [pA, .bvar 0]⟩ []
      (jOrdUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      rGJEqSwapM, rOrdLexSwap, argumentsValidAt, argumentValidAt, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jOrdUnderGt, pTriple, pEqPair, pM, pA]
  have hOrd2 : RuleApplication reg1GJValidated ⟨⟨"ord-lex-swap"⟩, [.bvar 0, pA]⟩ []
      (jOrdUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM (.bvar 0) pA) (pM pA (.bvar 0)))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      rGJEqSwapM, rOrdLexSwap, argumentsValidAt, argumentValidAt, Pattern.isGroundAt,
      Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jOrdUnderGt, pTriple, pEqPair, pM, pA]
  have hRefl1 : RuleApplication reg1GJValidated ⟨⟨"gj-refl-gt"⟩, [pA, .bvar 0, pM (.bvar 0) pA]⟩ []
      (jGJUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM (.bvar 0) pA) (pM (.bvar 0) pA))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, argumentsValidAt,
      argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList, RuleSchema.sideConditionsHold, instantiateSchemas?,
      instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?, lookupArgumentAt?,
      jGJUnderGt, pTriple, pEqPair, pM, pA]
  have hRefl2 : RuleApplication reg1GJValidated ⟨⟨"gj-refl-gt"⟩, [.bvar 0, pA, pM pA (.bvar 0)]⟩ []
      (jGJUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM pA (.bvar 0)) (pM pA (.bvar 0)))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, argumentsValidAt,
      argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt, Pattern.hasCanonicalBinderMetadata,
      Pattern.hasCanonicalBinderMetadataList, RuleSchema.sideConditionsHold, instantiateSchemas?,
      instantiateSchemasAt?, instantiateSchema?, instantiateSchemaAt?, lookupArgumentAt?,
      jGJUnderGt, pTriple, pEqPair, pM, pA]
  have hStepL : RuleApplication reg1GJValidated
      ⟨⟨"gj-stepL-gt"⟩, [pA, .bvar 0, pM pA (.bvar 0), pM (.bvar 0) pA, pM (.bvar 0) pA]⟩
      [ jSymEq1 (.lambda none (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))),
        jOrdUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))),
        jGJUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM (.bvar 0) pA) (pM (.bvar 0) pA)))) ]
      (jGJUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt,
      argumentsValidAt, argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jGJUnderGt, jSymEq1, jOrdUnderGt, pTriple, pEqPair, pM, pA]
  have hStepR : RuleApplication reg1GJValidated
      ⟨⟨"gj-stepR-gt"⟩, [.bvar 0, pA, pM (.bvar 0) pA, pM pA (.bvar 0), pM pA (.bvar 0)]⟩
      [ jSymEq1 (.lambda none (pEqPair (pM (.bvar 0) pA) (pM pA (.bvar 0)))),
        jOrdUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM (.bvar 0) pA) (pM pA (.bvar 0))))),
        jGJUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM pA (.bvar 0)) (pM pA (.bvar 0))))) ]
      (jGJUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      argumentsValidAt, argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jGJUnderGt, jSymEq1, jOrdUnderGt, pTriple, pEqPair, pM, pA]
  have hEqBr : RuleApplication reg1GJValidated ⟨⟨"gj-eq-swap-m"⟩, [pA, .bvar 0]⟩ []
      (jGJUnderEq (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit, rGJReflGt, rGJStepLGt, rGJStepRGt,
      rGJEqSwapM, argumentsValidAt, argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jGJUnderEq, pTriple, pEqPair, pM, pA]
  have hSplit : RuleApplication reg1GJValidated
      ⟨⟨"gj-split"⟩, [pA, .bvar 0, pM pA (.bvar 0), pM (.bvar 0) pA]⟩
      [ jGJUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))),
        jGJUnderEq (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))),
        jGJUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA)))) ]
      jGJReg1Goal := by
    apply (instantiateRule?_eq_some_iff_application).mp
    simp [instantiateRule?, reg1GJValidated, CalculusLanguageDef.validated, reg1GJGSLT,
      reg1GJRules, CalculusLanguageDef.lookupRule?, rGJSplit,
      argumentsValidAt, argumentValidAt, Pattern.isGroundAt, Pattern.isGroundListAt,
      Pattern.hasCanonicalBinderMetadata, Pattern.hasCanonicalBinderMetadataList,
      RuleSchema.sideConditionsHold, instantiateSchemas?, instantiateSchemasAt?, instantiateSchema?,
      instantiateSchemaAt?, lookupArgumentAt?, jGJReg1Goal, jGJAll1, jGJUnderGt, jGJUnderEq,
      pTriple, pEqPair, pM, pA]
  let dGt : Derivation reg1GJValidated
      (jGJUnderGt (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) :=
    .byRule _ hStepL
      (.cons (.byRule _ hSymFwd .nil)
        (.cons (.byRule _ hOrd1 .nil)
          (.cons (.byRule _ hRefl1 .nil) .nil)))
  let dEq : Derivation reg1GJValidated
      (jGJUnderEq (.lambda none (pTriple pA (.bvar 0) (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) :=
    .byRule _ hEqBr .nil
  let dLt : Derivation reg1GJValidated
      (jGJUnderGt (.lambda none (pTriple (.bvar 0) pA (pEqPair (pM pA (.bvar 0)) (pM (.bvar 0) pA))))) :=
    .byRule _ hStepR
      (.cons (.byRule _ hSymBwd .nil)
        (.cons (.byRule _ hOrd2 .nil)
          (.cons (.byRule _ hRefl2 .nil) .nil)))
  exact .byRule _ hSplit (.cons dGt (.cons dEq (.cons dLt .nil)))

theorem reg1GJDerivation_checkRaw :
    checkRaw reg1GJValidated jGJReg1Goal reg1GJDerivation.erase = true :=
  checkRaw_erase reg1GJDerivation

theorem reg1GJTheory_reduces :
    reg1GJTheory.MultiStep
      (Sum.inr (α := Pattern) [jGJReg1Goal])
      (Sum.inr (α := Pattern) []) :=
  (CalculusLanguageDef.toGSLT_derivability reg1GJGSLT reg1GJGSLT_admitted
    (ReductionRespectsEquations.of_equation_free reg1GJGSLT_eqFree) [jGJReg1Goal]).mp
    ⟨.cons reg1GJDerivation .nil⟩

/-- **End-to-End GSLT-Certified Universal Ground Joinability for `m(a, X) = m(X, a)`**:
    proved strictly via `reg1GJDerivation` and `reg1GJGSLT_derivation_sound`! -/
theorem reg1_open_axiom_gj_via_gslt (O : TotalGroundOrder reg1Sig)
    (hLex : ∀ u v : GroundTerm reg1Sig, O.lt v u → O.lt (reg1MulG v u) (reg1MulG u v))
    (g : GroundTerm reg1Sig) :
    GroundOrderedJoin reg1EqSet O (reg1MulG (.const .a) g) (reg1MulG g (.const .a)) :=
  reg1GJGSLT_derivation_sound O hLex reg1GJDerivation g

end OrderedCompletionGJGSLT

end Mettapedia.Logic.SaturatedModels.ProofCalculusGSLT
