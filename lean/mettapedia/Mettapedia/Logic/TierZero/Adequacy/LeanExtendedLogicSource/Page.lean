module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricAssembly
public import Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource.Completeness
public import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource

/-!
# The theory `Extended()` as it is read from the page

`LeanLogic.module` presents the logic of Lean's kernel. Its theory `Extended()` applies `LeanExt` to the core `Lean()`:
the core with its eleven inferences, and `let`, literals, the projections of structures and three more inferences.

`source` puts together what the applied theories contribute, in the order of their application, as the module system
resolves it. The kernel checks that this is what `ExtendedInferences` writes in Lean (`source_read`): the sorts and
constructors of the specification's terms, four judgments and fourteen inferences.

`derives` is derivability from the inferences of an input and those of an environment, and `answers` is what the
translated program returns. Both accept only an input with the judgments of the page. For the page itself, `derives` is
derivability from the fourteen inferences (`derives_source`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource

open Lean (DefinitionSafety)
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource (Block ModuleData)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.Languages.Lean.Spec
open Mettapedia.OSLF.MeTTaIL.Syntax (GrammarRule TypeDecl)
open Mettapedia.TypeTheory.JudgmentDerivation
open Mettapedia.TypeTheory.TelescopeJudgment
open LeanHypothetical (E EE)
open LeanLogicSource (LeanLogic.module LeanLogic.judgments constructor constructors sorts)

/-! ## The theory `Extended()` on the page -/

/-- The theory that a body extends. -/
def extends? : ModuleSource.Expr → ModuleSource.Expr
  | .extend base _ => base.getD (.extend none [])
  | e => e

/-- The sorts and constructors that a body declares itself. -/
def grammar? : ModuleSource.Expr → Option (List TypeDecl × List GrammarRule)
  | .extend _ [.types ts, .terms cs []] => some (ts, cs)
  | .extend _ _ => none
  | _ => some ([], [])

/-- What the theories applied in `Extended()` contribute, in the order of their application. The argument gives the
contribution of each theory of the page. -/
def contributions {B : Type} (parts : List (String × B)) : Option (List B) :=
  let page : ModuleData :=
    { LeanLogic.module with
      theories := LeanLogic.module.theories.map fun t => { t with body := extends? t.body }
      entry := some (["Extended"], []) }
  match ModuleSource.ParametricAssembly.plan ⟨page, parts.map fun part => (part.1, [part.2])⟩ with
  | .ok entry => entry.layers.mapM fun
    | .own [part] => some part
    | _ => none
  | .error _ => none

/-- The sort of literals. -/
def addedSorts : List TypeDecl := [⟨"Literal", .ast⟩]

/-- The constructors for `let`, literals and projections. -/
def addedConstructors : List GrammarRule :=
  [constructor "lean:let" "Expr" [.simple "v" E, .simple "A" E, .abstractionNamed (some "x") "b" EE],
   constructor "lean:natVal" "Literal" [.simple "n" (.base "Index")],
   constructor "lean:strVal" "Literal" [.simple "s" (.base "Text")],
   constructor "lean:lit" "Expr" [.simple "l" (.base "Literal")],
   constructor "lean:proj" "Expr" [.simple "S" (.base "Name"), .simple "i" (.base "Index"), .simple "e" E]]

/-- **The judgments and inferences of `Extended()`**, as they are read from the page, if its sorts and constructors are
those of the specification's terms. -/
def source : Option Blocks := do
  let grammars ← (← contributions (LeanLogic.module.theories.map fun t => (t.name, grammar? t.body))).mapM id
  guard (grammars.flatMap (·.1) = sorts ++ addedSorts ∧ grammars.flatMap (·.2) = constructors ++ addedConstructors)
  let parts ← contributions LeanLogic.judgments
  return ⟨parts.flatMap (·.declarations), parts.flatMap (·.formation), parts.flatMap (·.inferences)⟩

/-- **The page contains the four judgments and the fourteen inferences** that are written in Lean in
`ExtendedInferences`, in this order, and `≡` as the formation of terms. -/
theorem source_read : source = some ⟨extendedDecls, [("Expr", "eq")], extendedRows⟩ := by decide +kernel

/-- The inferences of an input with the judgments of the page. -/
def rules? (input : Option Blocks) : Option (List Inference) := do
  let b ← input
  guard (b.declarations = extendedDecls ∧ b.formation = [("Expr", "eq")])
  return b.inferences

theorem rules_read : rules? source = some extendedRows := by
  rw [source_read]
  rfl

/-! ## Derivability -/

section Derivability

variable (pg : ProjGuardPolicy) (E : Env) (eqs : Equation → Prop) (U : ℕ) (safety : DefinitionSafety)

/-- What the inferences of the input derive together with those of the environment. -/
def derives (input : Option Blocks) (p : Sequent (judgments (model Expr) extendedDecls)) : Prop :=
  ∃ rules, rules? input = some rules ∧
    Nonempty (Derivation ((theory pg E eqs U safety rules).signature weakening.wk) p)

/-- What the translated program answers: a derivation is found by calls for its premises. -/
def answers (input : Option Blocks) (p : Sequent (judgments (model Expr) extendedDecls)) : Prop :=
  ∃ rules, rules? input = some rules ∧
    ∃ t, JudgmentCalls.returns (TelescopeCalls.layout weakening
      ((TelescopeCalls.Authored.order (model Expr) extendedDecls rules).sum
        (environmentOrder pg E eqs U safety))) p t

variable {pg E eqs U safety}

theorem answers_iff (input : Option Blocks) (p : Sequent (judgments (model Expr) extendedDecls)) :
    answers pg E eqs U safety input p ↔ derives pg E eqs U safety input p := by
  unfold answers derives
  exact exists_congr fun _ => and_congr_right fun _ => JudgmentCalls.answers_iff _ _

/-- What the page derives is what its fourteen inferences derive. -/
theorem derives_source {n : ℕ} {H : List J} {j : J} :
    derives pg E eqs U safety source ⟨n, H, j⟩ ↔ Derives pg E eqs U safety n H j := by
  constructor
  · rintro ⟨rules, read, d⟩
    rw [rules_read, Option.some.injEq] at read
    subst read
    exact d
  · exact fun d => ⟨_, rules_read, d⟩

end Derivability

/-! ## Changed pages -/

/-- Without `≡` as the formation of terms the page is refused. -/
theorem missing_formation : rules? (source.map fun b => { b with formation := [] }) = none := by
  rw [source_read]
  rfl

/-- A page whose `Zeta` does not ask for the type of the value is another page. -/
theorem changed_zeta :
    rules? (source.map fun b => { b with inferences := b.inferences.map fun r =>
      if r.name = "Zeta" then { r with premises := r.premises.drop 1 } else r }) ≠ rules? source := by
  rw [source_read]
  decide +kernel

end Mettapedia.Logic.TierZero.Adequacy.LeanExtendedLogicSource
