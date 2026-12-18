module

public import Mettapedia.Logic.TierZero.Adequacy.LeanHypotheticalCalls
public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentCommands

/-!
# The core judgments of the authored Lean logic

The module frontend reads the source at elaboration. The kernel checks the resulting
declarations, formation annotation and ordered inferences. The interpretation supplies
the term model and the environment's rules for constants, equations and levels.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource

open Lean4Lean
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.TypeTheory.TelescopeJudgment
open Mettapedia.TypeTheory.JudgmentDerivation
open LeanHypothetical

section
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
#judgment_module_file "../../../../../../metta/gslt/module/LeanLogic.module"
end

open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TermParam TypeDecl)

/-- Constructor interface for the Lean term model, including the scope
and name of each abstraction. -/
def sorts : List TypeDecl :=
  [⟨"Expr", .ast⟩, ⟨"Level", .ast⟩, ⟨"Name", .ast⟩,
   ⟨"Text", .builtinString⟩, ⟨"Index", .builtinInt⟩]

def constructor (label result : String) (ps : List TermParam) : GrammarRule :=
  { label, category := result, params := ps,
    syntaxPattern := .terminal label :: ps.map fun p => .nonTerminal p.bodyName }

def constructors : List GrammarRule :=
  let binary : List TermParam := [.simple "l" L, .simple "m" L]
  let binderParams : List TermParam := [.simple "A" E, .abstractionNamed (some "x") "b" EE]
  [constructor "lean:zero" "Level" [],
   constructor "lean:succ" "Level" [.simple "l" L],
   constructor "lean:max" "Level" binary,
   constructor "lean:imax" "Level" binary,
   constructor "lean:param" "Level" [.simple "i" (.base "Index")],
   constructor "lean:anonymous" "Name" [],
   constructor "lean:str" "Name" [.simple "p" (.base "Name"), .simple "s" (.base "Text")],
   constructor "lean:num" "Name" [.simple "p" (.base "Name"), .simple "k" (.base "Index")],
   constructor "lean:sort" "Expr" [.simple "l" L],
   constructor "lean:const" "Expr" [.simple "c" (.base "Name"), .simple "ls" (.collection .vec L)],
   constructor "lean:app" "Expr" [.simple "f" E, .simple "a" E],
   constructor "lean:lam" "Expr" binderParams,
   constructor "lean:pi" "Expr" binderParams]

/-- Only the selected, parameter-free core theory is interpreted here. Require a
unique declaration of that name and a language with no extra computational rules. -/
def core? (m : ModuleData) (blocks : List (String × Blocks)) : Option Blocks := do
  let ⟨[], "LeanLogic", theories, some (["Lean"], [])⟩ := m | none
  let [⟨_, [], .extend (some (.extend none [])) [.types ts, .terms cs []]⟩] :=
    theories.filter (·.name == "Lean") | none
  guard (ts = sorts ∧ cs = constructors)
  let [(_, b)] := blocks.filter (·.1 == "Lean") | none
  return b

def source := core? LeanLogic.module LeanLogic.judgments

/-- All three judgment forms, their formation guard and all eleven inferences.
The reference definitions here are independent of the file reader. -/
theorem source_read :
    source = some ⟨leanDecls, [("Expr", "eq")], leanRows⟩ := by decide +kernel

/-- Admit precisely the judgment interface of the term model. The ordered
inferences come from the input, including their scoped premises. -/
def rules? (input : Option Blocks) : Option (List Inference) := do
  let b ← input
  guard (b.declarations = leanDecls ∧ b.formation = [("Expr", "eq")])
  return b.inferences

theorem rules_read : rules? source = some leanRows := by
  rw [source_read]
  rfl

variable (env : VEnv) (U : ℕ)

def theory (rules : List Inference) :=
  sum (signature model leanDecls rules) (envSignature env U)

def derives (input : Option Blocks) (p : Sequent (judgments model leanDecls)) : Prop :=
  ∃ rules, rules? input = some rules ∧
    Nonempty (Derivation ((theory env U rules).signature weakening.wk) p)

def answers (input : Option Blocks) (p : Sequent (judgments model leanDecls)) : Prop :=
  ∃ rules, rules? input = some rules ∧
    ∃ t, JudgmentCalls.returns (TelescopeCalls.layout weakening
      ((TelescopeCalls.Authored.order model leanDecls rules).sum
        (LeanHypotheticalCalls.envOrder env U))) p t

theorem answers_iff (input : Option Blocks) (p : Sequent (judgments model leanDecls)) :
    answers env U input p ↔ derives env U input p := by
  unfold answers derives
  exact exists_congr fun _ => and_congr_right fun _ => JudgmentCalls.answers_iff _ _

theorem derivable_iff (closed : LeanCore.EnvClosed env) (Γ : List VExpr) (e e' A : VExpr) :
    derives env U source ⟨Γ.length, hyps Γ, eqJ e e' A⟩ ↔ env.IsDefEq U Γ e e' A := by
  rw [← derives_iff_isDefEq closed Γ e e' A]
  constructor
  · rintro ⟨rs, hrs, d⟩
    rw [rules_read, Option.some.injEq] at hrs
    subst rs
    exact d
  · exact fun d => ⟨_, rules_read, d⟩

theorem transform_iff (closed : LeanCore.EnvClosed env) (Γ : List VExpr) (e e' A : VExpr) :
    answers env U source ⟨Γ.length, hyps Γ, eqJ e e' A⟩ ↔ env.IsDefEq U Γ e e' A :=
  (answers_iff env U _ _).trans (derivable_iff env U closed Γ e e' A)

theorem identity :
    answers env U source ⟨(0 : ℕ), [], eqJ (.lam (.sort .zero) (.bvar 0))
      (.lam (.sort .zero) (.bvar 0)) (.forallE (.sort .zero) (VExpr.sort .zero).lift)⟩ :=
  (answers_iff env U _ _).mpr ⟨_, rules_read, Controls.identity_derivable⟩

theorem outside (depth : Nat) (x A : VExpr) :
    ¬ answers env U source ⟨depth, [], lookupJ x A⟩ := by
  rintro ⟨rs, hrs, t, ht⟩
  rw [rules_read, Option.some.injEq] at hrs
  subst rs
  exact LeanHypotheticalCalls.outside env U depth x A ⟨t, ht⟩

theorem missing_formation :
    rules? (source.map fun b => {b with formation := []}) = none := by
  rw [source_read]
  rfl

theorem reversed_beta :
    rules? (source.map fun b => {b with inferences := b.inferences.map fun r =>
      if r.name == "Beta" then {r with premises := r.premises.reverse} else r}) ≠
      rules? source := by
  rw [source_read]
  decide +kernel

#print axioms source_read
#print axioms derivable_iff
#print axioms transform_iff
#print axioms outside
end Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
