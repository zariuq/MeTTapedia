module

public import Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck
public import Mettapedia.GSLT.Compilation.Uniform.TypedCorrespondenceProcessCalculi
public import Mettapedia.GSLT.LanguageDef.CaptureScope

/-!
# Controls of totality

* **Shapes the compiler reads, each agreeing with the reference step.**
  - `takingWhole_steps`: a query splices a bag rest the left side bound as a whole value; the query matches it again
    against the row, so `Take({a, b}, {b})` steps to `a`.
  - `splittingVector_steps`: a query's output binds a vector rest nothing bound before; `Split([a, b, c])` steps to
    `Pair(a, [b, c])`.
  - `askingUnder_steps`: a query's argument holds a binder; `Under(λ.a)` steps to `λ.a`.
  - `hidingFresh_steps`: a freshness test reads a term with a bag, its rest one the left side matched; `Hide(m, {a, b})`
    steps to `{a, b}`.
  - `substituting_steps`: a query's argument is an explicit substitution, `Sub(x) ~> b` when `x = b[v]`; `Sub(c[a])`
    steps to `c`. The rule moves `b` out from under the substitution's binder, and the compiled clause lowers it there,
    as the reference does. `substituting_needs_lowering` shows why the rule needs lowering, not a copy: an outer
    reference in `b` moves from index 1 to 0 (`substituting_lowers`: `Sub(f(#1)[a])` steps to `f(#0)`), and a `b` that
    uses the substituted variable has no reduct (`substituting_refuses_binder_use`: no step from `Sub(f(#0)[a])`).
  - `collapsingSoups_compiles`: an equation one orientation of which leaves a rest unbound compiles through the other.
    The unbound orientation has no clauses, so its shape is not read (`collapseBackward_refused` shows that shape alone
    would be refused).
* **Equations under binding declarations.**
  - `exchangingRestrictions_total` (positive): the exchange of two restrictions, `ν.ν.P = ν.ν.P` with `P` receiving the
    two restricted names swapped on the right, is outside the ordinary matcher's reading; it is well-formed and
    compilable, so totality applies to it.
  - `exchangeBesideRest_refused`, `exchangeBesideRest_not_compilable` (negative): the exchange beside the rest of a
    soup is typed against its declaration and well-formed, but the clauses under a declaration read no side with a
    rest: it is refused by name (`declaredBinding`) and not compilable.
  - `swappingRestrictions_not_compilable` (negative): a rule under the exchange's declaration is refused by name, as
    its compiled triple reads it by the capture convention; it is not compilable.
  - `declaring_untyped` (negative): over no grammar, a declared equation is typed nowhere and refused as untyped
    (`equationUntyped`); the presentation does not validate, and it is not compilable.
* **A step premise and the depth at which it steps** (`premiseStepDepths`).
  - `stepInPlace_compiles` (positive): `Abs(λ.t) ~> Abs(λ.u)` when `t ~> u`, its source read where it was captured, is
    well-formed and compilable.
  - `stepUnder_not_wellFormed` (negative): with the source `G(t)`, stepped at depth zero, shallower than `t`'s capture,
    a typing of the premise at its step depth would give `t` the empty scope, so the rule is not well-formed.
  - `stepUnder_lowers` (positive) and `stepUnder_refuses_binder_use` (negative): the compiler reads the same rule by the
    capture convention, as the reference does. `Abs(λ.G(a))` steps to `Abs(λ.H(a))`, `t`'s value lowered to the
    premise's depth; `Abs(λ.G(#0))` takes no step, its value naming the binder it would leave.
  - `stepUnderScoped_steps` (positive): the same step under one declared binder steps at `t`'s capture; it is
    well-formed and compilable, and `Abs(λ.G(#0))` steps to `Abs(λ.H(#0))`.
* **Shapes the compiler refuses, which are not compilable or not well-formed** (each with its refusal):
  - `binderSides_not_compilable`: an equation both of whose sides are binders, so its sides determine no sort; it is
    well-formed, and not compilable;
  - `freshWhole_not_compilable`: a freshness test splicing a rest bound as a whole value;
  - `sourceWhole_not_wellFormed`: a step premise whose source splices a rest bound as a whole value;
  - `unboundRest_not_wellFormed`: a rule whose right side splices a rest nothing binds.
* **A well-formed, compilable calculus**: the ρ-calculus read from its module source, with its communication, its bag
  congruence and its quote–drop equation, is well-formed and compilable, decided by the checkers (`rho_wellFormed`,
  `rho_compilable`), so totality applies to it (`rho_total`).
-/


@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.TotalityControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step checkStep_eq_some_iff)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ruleReduct? captureSites premiseStepDepth?)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open DemandTransformation (Derives)
open DemandRules (premiseRelations stepRelation derives_step_iff)
open EquationRules (clausesOf clausesOf_spec LanguageOpenRows)
open EquationRules.Controls (empty_dataRows eq_error_of_refusalOf constant)
open Totality (WellFormed Compilable clausesOf_total)
open WellFormedCheck (wellFormed_of_check compilable_iff_check)
open TypedCorrespondenceModules (procSort)
open Mettapedia.GSLT.Corpus (rho)

/-- `{xs}`, a bag. -/
def bag (items : List Pattern) : Pattern := .collection .hashBag items none

/-- `[xs]`, a vector. -/
def vec (items : List Pattern) : Pattern := .collection .vec items none

/-- A constant. -/
def atom (label : String) : Pattern := .apply label []

/-! ## An explicit premise's result sort -/

open Mettapedia.GSLT.LanguageDef.SortedRewritingControls (rhoTyped commSource commTarget)

private theorem rho_communication_premise_sorted :
    WellFormedCheck.checkPremiseTypingAt rhoTyped [] .empty [] []
      (.scopedStep (.root TypeExpr.proc commSource commTarget)) = true := by
  decide +kernel

private theorem rho_communication_wrong_sort_refused :
    WellFormedCheck.checkPremiseTypingAt rhoTyped [] .empty [] []
      (.scopedStep (.root TypeExpr.name commSource commTarget)) = false := by
  decide +kernel

#print axioms rho_communication_premise_sorted
#print axioms rho_communication_wrong_sort_refused

/-! ## A bag rest bound whole, spliced into a request -/

/-- `Take(x, m) ~> p` when `x = {p, ...m}`: the left side binds `m` as a whole value, and the query splices it. -/
def takeWhole : RewriteRule where
  name := "takeWhole"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .collection .hashBag [.fvar "p"] (some "m")]]
  left := .apply "Take" [.fvar "x", .fvar "m"]
  right := .fvar "p"

def takingWhole : LanguageDef.Source := { LanguageDef.Source.empty "takingWhole" with rewrites := [takeWhole] }

/-- **Positive**: `Take({a, b}, {b})` steps to `a`: the request splices `m`'s elements, and the query matches `m`
again against the row, so `p` is the element `{b}` leaves; the compiled program derives the step. -/
theorem takingWhole_steps : ∃ program, clausesOf takingWhole [] = .ok program ∧
    Step RelationEnv.empty takingWhole (.apply "Take" [bag [atom "a", atom "b"], bag [atom "b"]]) (atom "a") ∧
    Derives (premiseRelations RelationEnv.empty takingWhole) program stepRelation
      (encode (.apply "Take" [bag [atom "a", atom "b"], bag [atom "b"]])) (encode (atom "a")) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf takingWhole [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty takingWhole (.apply "Take" [bag [atom "a", atom "b"], bag [atom "b"]])
      (atom "a") :=
    ⟨.rule 0 [("m", bag [atom "b"]), ("x", bag [atom "a", atom "b"])]
      [.base [("p", atom "a"), ("m", bag [atom "b"]), ("x", bag [atom "a", atom "b"])]],
      (checkStep_eq_some_iff _ takingWhole _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-! ## A vector rest bound by a query's output -/

/-- `Split(x) ~> Pair(h, t)` when `x = [h, ...t]`: the query's output binds `t` as a whole vector. -/
def splitVector : RewriteRule where
  name := "splitVector"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .collection .vec [.fvar "h"] (some "t")]]
  left := .apply "Split" [.fvar "x"]
  right := .apply "Pair" [.fvar "h", .fvar "t"]

def splittingVector : LanguageDef.Source := { LanguageDef.Source.empty "splittingVector" with rewrites := [splitVector] }

/-- The built-in equality, its left side bound, answers data wherever its arguments match. -/
theorem splittingVector_openRows (relEnv : RelationEnv)
    (own : ∀ asked row, row ∈ relEnv.tuples "eq" asked → OrderedMatching.isDataList row = true) :
    LanguageOpenRows relEnv splittingVector :=
  ⟨fun rule member => by
      simp only [splittingVector, List.mem_singleton] at member
      subst member
      exact StepPremises.openRows_eq own (by decide) _,
    fun _ member => absurd member List.not_mem_nil, fun _ member => absurd member List.not_mem_nil⟩

/-- **Positive**: `Split([a, b, c])` steps to `Pair(a, [b, c])`: the request carries `t` as an open vector tail, and
matching the row binds `t` to the vector `[b, c]` by wrapping its list; the compiled program derives the step. -/
theorem splittingVector_steps : ∃ program, clausesOf splittingVector [] = .ok program ∧
    Step RelationEnv.empty splittingVector (.apply "Split" [vec [atom "a", atom "b", atom "c"]])
      (.apply "Pair" [atom "a", vec [atom "b", atom "c"]]) ∧
    Derives (premiseRelations RelationEnv.empty splittingVector) program stepRelation
      (encode (.apply "Split" [vec [atom "a", atom "b", atom "c"]]))
      (encode (.apply "Pair" [atom "a", vec [atom "b", atom "c"]])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf splittingVector [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty splittingVector (.apply "Split" [vec [atom "a", atom "b", atom "c"]])
      (.apply "Pair" [atom "a", vec [atom "b", atom "c"]]) :=
    ⟨.rule 0 [("x", vec [atom "a", atom "b", atom "c"])]
      [.base [("t", vec [atom "b", atom "c"]), ("h", atom "a"), ("x", vec [atom "a", atom "b", atom "c"])]],
      (checkStep_eq_some_iff _ splittingVector _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (splittingVector_openRows _ fun _ _ inside => absurd inside List.not_mem_nil).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-! ## A binder in a query's argument -/

/-- `Under(x) ~> λ.y` when `x = λ.y`: the query's argument holds a binder. -/
def underQuery : RewriteRule where
  name := "underQuery"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .lambda none (.fvar "y")]]
  left := .apply "Under" [.fvar "x"]
  right := .lambda none (.fvar "y")

def askingUnder : LanguageDef.Source := { LanguageDef.Source.empty "askingUnder" with rewrites := [underQuery] }

/-- **Positive**: `Under(λ.a)` steps to `λ.a`, the binder asked and matched under it; the compiled program derives
the step. -/
theorem askingUnder_steps : ∃ program, clausesOf askingUnder [] = .ok program ∧
    Step RelationEnv.empty askingUnder (.apply "Under" [.lambda none (atom "a")]) (.lambda none (atom "a")) ∧
    Derives (premiseRelations RelationEnv.empty askingUnder) program stepRelation
      (encode (.apply "Under" [.lambda none (atom "a")])) (encode (.lambda none (atom "a"))) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf askingUnder [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty askingUnder (.apply "Under" [.lambda none (atom "a")])
      (.lambda none (atom "a")) :=
    ⟨.rule 0 [("x", .lambda none (atom "a"))] [.base [("y", atom "a"), ("x", .lambda none (atom "a"))]],
      (checkStep_eq_some_iff _ askingUnder _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-! ## A freshness test reading a bag -/

/-- `Hide(n, {...r}) ~> {...r}` when `n` is fresh in `{...r}`: the test reads a bag whose rest the left side matched. -/
def hide : RewriteRule where
  name := "hide"
  typeContext := []
  premises := [.freshness { varName := "n", term := .collection .hashBag [] (some "r") }]
  left := .apply "Hide" [.fvar "n", .collection .hashBag [] (some "r")]
  right := .collection .hashBag [] (some "r")

def hidingFresh : LanguageDef.Source := { LanguageDef.Source.empty "hidingFresh" with rewrites := [hide] }

/-- **Positive**: `Hide(m, {a, b})` steps to `{a, b}`, the name `m` fresh in the bag; the compiled program derives the
step. -/
theorem hidingFresh_steps : ∃ program, clausesOf hidingFresh [] = .ok program ∧
    Step RelationEnv.empty hidingFresh (.apply "Hide" [.fvar "m", bag [atom "a", atom "b"]]) (bag [atom "a", atom "b"]) ∧
    Derives (premiseRelations RelationEnv.empty hidingFresh) program stepRelation
      (encode (.apply "Hide" [.fvar "m", bag [atom "a", atom "b"]])) (encode (bag [atom "a", atom "b"])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf hidingFresh [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty hidingFresh (.apply "Hide" [.fvar "m", bag [atom "a", atom "b"]])
      (bag [atom "a", atom "b"]) :=
    ⟨.rule 0 [("r", bag [atom "a", atom "b"]), ("n", .fvar "m")]
      [.base [("r", bag [atom "a", atom "b"]), ("n", .fvar "m")]],
      (checkStep_eq_some_iff _ hidingFresh _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-! ## An equation read through its one orientation with clauses -/

/-- `{a, ...r} = {}`: every soup holding `a` is the empty soup. Read forward, it binds `r`; read backward, it would
leave `r` unbound. -/
def collapse : Equation where
  name := "collapse"
  typeContext := [("r", .collection .hashBag (.base "Mol"))]
  premises := []
  left := .collection .hashBag [atom "a"] (some "r")
  right := bag []

def collapsingSoups : LanguageDef.Source :=
  { LanguageDef.Source.empty "collapsingSoups" with
    terms := [constant "a" "Mol", constant "b" "Mol", EquationRules.Controls.soupRule], equations := [collapse] }

/-- **Negative**: the backward orientation alone, which leaves `r` unbound, is refused for its shape. -/
theorem collapseBackward_refused :
    DemandRules.tripleChecked DemandRules.tripleClause EquationRules.equationRelation "collapse" collapse.right
      collapse.left [] = .error (.restOfResult "collapse") := eq_error_of_refusalOf (by decide)

/-- **Positive**: the equation compiles: only its forward orientation, typed and binding its variables, has clauses. -/
theorem collapsingSoups_compiles : (clausesOf collapsingSoups []).isOk = true := by decide

/-! ## An explicit substitution in a query's argument -/

/-- `Sub(x) ~> b` when `x = b[v]`: a query whose argument is an explicit substitution. -/
def substitutingQuery : RewriteRule where
  name := "substitutingQuery"
  typeContext := []
  premises := [.relationQuery "eq" [.fvar "x", .subst (.fvar "b") (.fvar "v")]]
  left := .apply "Sub" [.fvar "x"]
  right := .fvar "b"

def substituting : LanguageDef.Source := { LanguageDef.Source.empty "substituting" with rewrites := [substitutingQuery] }

/-- **Positive**: `Sub(c[a])` steps to `c`: the request instantiates the substitution, as the source's request does,
and the argument is matched against the row structurally. `b` is captured under the binder of the explicit
substitution `b[v]` and used outside it, so the compiled clause lowers its value past that binder, as the reference
step does; the compiled program derives the step. -/
theorem substituting_steps : ∃ program, clausesOf substituting [] = .ok program ∧
    Step RelationEnv.empty substituting (.apply "Sub" [.subst (atom "c") (atom "a")]) (atom "c") ∧
    Derives (premiseRelations RelationEnv.empty substituting) program stepRelation
      (encode (.apply "Sub" [.subst (atom "c") (atom "a")])) (encode (atom "c")) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf substituting [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty substituting (.apply "Sub" [.subst (atom "c") (atom "a")]) (atom "c") :=
    ⟨.rule 0 [("x", .subst (atom "c") (atom "a"))]
      [.base [("v", atom "a"), ("b", atom "c"), ("x", .subst (atom "c") (atom "a"))]],
      (checkStep_eq_some_iff _ substituting _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- The final bindings of `Sub(b[a])`: the query binds `b` under the substitution's binder. -/
def substitutionBindings (b : Pattern) : Bindings := [("v", atom "a"), ("b", b), ("x", .subst b (atom "a"))]

/-- **Why the rule needs lowering, not a copy.** With `b := f(#1)`, a reference to a binder outside the substitution,
the rule's reduct lowers `b` past the substitution's binder to `f(#0)`; an unlowered copy, as the compiler's clause read
the rule before, gives `f(#1)`, a reference to the wrong binder. With `b := f(#0)`, which uses the substituted variable,
the rule has no reduct; the copy gives `f(#0)`, which captures the reference. -/
theorem substituting_needs_lowering :
    ruleReduct? substitutingQuery (substitutionBindings (.apply "f" [.bvar 1])) = some (.apply "f" [.bvar 0]) ∧
      applyBindings (substitutionBindings (.apply "f" [.bvar 1])) substitutingQuery.right = .apply "f" [.bvar 1] ∧
      ruleReduct? substitutingQuery (substitutionBindings (.apply "f" [.bvar 0])) = none ∧
      applyBindings (substitutionBindings (.apply "f" [.bvar 0])) substitutingQuery.right = .apply "f" [.bvar 0] := by
  decide +kernel

/-- `Sub(b[a])`. -/
def substitutedAt (b : Pattern) : Pattern := .apply "Sub" [.subst b (atom "a")]

/-- **Positive, a value lowered**: in `Sub(f(#1)[a])`, `b := f(#1)` refers to a binder outside the substitution. The
rule lowers it past the substitution's binder to `f(#0)`, and the compiled program derives exactly that step, not the
copy `f(#1)`. -/
theorem substituting_lowers : ∃ program, clausesOf substituting [] = .ok program ∧
    Step RelationEnv.empty substituting (substitutedAt (.apply "f" [.bvar 1])) (.apply "f" [.bvar 0]) ∧
    Derives (premiseRelations RelationEnv.empty substituting) program stepRelation
      (encode (substitutedAt (.apply "f" [.bvar 1]))) (encode (.apply "f" [.bvar 0])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf substituting [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty substituting (substitutedAt (.apply "f" [.bvar 1])) (.apply "f" [.bvar 0]) :=
    ⟨.rule 0 [("x", .subst (.apply "f" [.bvar 1]) (atom "a"))] [.base (substitutionBindings (.apply "f" [.bvar 1]))],
      (checkStep_eq_some_iff _ substituting _).mp (by decide +kernel)⟩
  exact ⟨program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- **Negative, a value that uses the binder**: in `Sub(f(#0)[a])`, `b := f(#0)` uses the substituted variable, so the
rule has no reduct there. The reference does not step `Sub(f(#0)[a])`, and the compiled program derives no step from
it: its lowering of `b` fails. -/
theorem substituting_refuses_binder_use {program : List DemandTransformation.Clause}
    (computed : clausesOf substituting [] = .ok program) :
    (∀ t, ¬ Step RelationEnv.empty substituting (substitutedAt (.apply "f" [.bvar 0])) t) ∧
      ∀ w, ¬ Derives (premiseRelations RelationEnv.empty substituting) program stepRelation
        (encode (substitutedAt (.apply "f" [.bvar 0]))) w := by
  have none_ : ∀ t, ¬ Step RelationEnv.empty substituting (substitutedAt (.apply "f" [.bvar 0])) t := by
    intro t stepped
    rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.step_iff_mem_of_enough (fuel := 1) (by decide +kernel)] at stepped
    have empty : (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt RelationEnv.empty substituting 1
        (substitutedAt (.apply "f" [.bvar 0]))).map (·.2) = [] := by decide +kernel
    rw [empty] at stepped
    exact List.not_mem_nil stepped
  refine ⟨none_, fun w derived => ?_⟩
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  exact none_ t step

/-! ## A step premise and the depth at which it steps -/

/-- An abstraction `Abs(λ.body)` over terms of sort `T`. -/
def absRule : GrammarRule :=
  { label := "Abs", category := "T", params := [.abstraction "body" (.arrow (.base "T") (.base "T"))],
    syntaxPattern := [] }

/-- A unary constructor `G(x)` of sort `T`. -/
def gRule : GrammarRule := { label := "G", category := "T", params := [.simple "x" (.base "T")], syntaxPattern := [] }

/-- A unary constructor `H(x)` of sort `T`. -/
def hRule : GrammarRule := { label := "H", category := "T", params := [.simple "x" (.base "T")], syntaxPattern := [] }

/-- `G(x) ~> H(x)`. -/
def gToH : RewriteRule where
  name := "gToH"
  typeContext := [("x", .base "T")]
  premises := []
  left := .apply "G" [.fvar "x"]
  right := .apply "H" [.fvar "x"]

/-- `Abs(λ.t) ~> Abs(λ.u)` when `t ~> u`: the premise's source is `t` itself. -/
def stepInPlace : RewriteRule where
  name := "stepInPlace"
  typeContext := [("t", .base "T"), ("u", .base "T")]
  premises := [.congruence (.fvar "t") (.fvar "u")]
  left := .apply "Abs" [.lambda none (.fvar "t")]
  right := .apply "Abs" [.lambda none (.fvar "u")]

def steppingInPlace : LanguageDef.Source :=
  { LanguageDef.Source.empty "steppingInPlace" with
    types := [{ name := "T" }], terms := [absRule, gRule], rewrites := [stepInPlace] }

/-- **Positive**: `Abs(λ.t) ~> Abs(λ.u)` when `t ~> u`. The premise steps where its source `t` was captured, under the
binder above both its endpoints, and is typed there: the rule is well-formed and compilable, and its clauses are
computed. -/
theorem stepInPlace_compiles : WellFormed [] steppingInPlace ∧ Compilable steppingInPlace ∧
    ∃ program, clausesOf steppingInPlace [] = .ok program := by
  have wellFormed : WellFormed [] steppingInPlace := wellFormed_of_check (by decide_cbv)
  have compilable : Compilable steppingInPlace := compilable_iff_check.mpr (by decide_cbv)
  exact ⟨wellFormed, compilable, clausesOf_total wellFormed compilable []⟩

/-- `Abs(λ.G(t)) ~> Abs(λ.u)` when `G(t) ~> u`: the premise's source is a term holding `t`. -/
def stepUnder : RewriteRule where
  name := "stepUnder"
  typeContext := [("t", .base "T"), ("u", .base "T")]
  premises := [.congruence (.apply "G" [.fvar "t"]) (.fvar "u")]
  left := .apply "Abs" [.lambda none (.apply "G" [.fvar "t"])]
  right := .apply "Abs" [.lambda none (.fvar "u")]

def steppingUnder : LanguageDef.Source :=
  { LanguageDef.Source.empty "steppingUnder" with
    types := [{ name := "T" }], terms := [absRule, gRule, hRule], rewrites := [stepUnder, gToH] }

/-- The step of `G(t)` to `u` under one declared binder of sort `T`. -/
def underOneBinder : ScopedStepPremise where
  binders := [.base "T"]
  resultType := .base "T"
  source := .apply "G" [.fvar "t"]
  target := .fvar "u"

/-- `Abs(λ.G(t)) ~> Abs(λ.u)` when `G(t) ~> u` under one declared binder. -/
def stepUnderScoped : RewriteRule where
  name := "stepUnderScoped"
  typeContext := [("t", .base "T"), ("u", .base "T")]
  premises := [.scopedStep underOneBinder]
  left := .apply "Abs" [.lambda none (.apply "G" [.fvar "t"])]
  right := .apply "Abs" [.lambda none (.fvar "u")]

def steppingUnderScoped : LanguageDef.Source :=
  { LanguageDef.Source.empty "steppingUnderScoped" with
    types := [{ name := "T" }], terms := [absRule, gRule, hRule], rewrites := [stepUnderScoped, gToH] }

/-- **The depths at which the premises step**: `t ~> u` at `t`'s capture under `Abs`'s binder; `G(t) ~> u` at depth
zero, its source a term; the same step under one declared binder at depth one; a relation query at none. -/
theorem premiseStepDepths :
    premiseStepDepth? (captureSites stepInPlace) (.congruence (.fvar "t") (.fvar "u")) = some 1 ∧
      premiseStepDepth? (captureSites stepUnder) (.congruence (.apply "G" [.fvar "t"]) (.fvar "u")) = some 0 ∧
      premiseStepDepth? (captureSites stepUnderScoped) (.scopedStep underOneBinder) = some 1 ∧
      premiseStepDepth? (captureSites takeWhole)
        (.relationQuery "eq" [.fvar "x", .collection .hashBag [.fvar "p"] (some "m")]) = none := by
  decide +kernel

/-- `Abs(λ.G(a))`: the source's value is closed. -/
def closedUnder : Pattern := .apply "Abs" [.lambda none (.apply "G" [atom "a"])]

/-- `Abs(λ.G(#0))`: the source's value names `Abs`'s binder. -/
def boundUnder : Pattern := .apply "Abs" [.lambda none (.apply "G" [.bvar 0])]

/-- **Negative**: `Abs(λ.G(t)) ~> Abs(λ.u)` when `G(t) ~> u` is not well-formed, against any relation signatures. Its
premise steps at depth zero, so a typing of it is under no binder, where `t` would have the empty scope; the left side
captures `t` under `Abs`'s binder. -/
theorem stepUnder_not_wellFormed (signatures : List LogicRelationDecl) : ¬ WellFormed signatures steppingUnder := by
  intro wellFormed
  obtain ⟨scope, type, sorted⟩ := (wellFormed.rules stepUnder List.mem_cons_self).sorted
  obtain ⟨binders, typed, -, atDepth⟩ := sorted.premisesTyped _ List.mem_cons_self
  have shallow : binders.length = 0 := atDepth 0 (Option.mem_def.mpr (by decide +kernel))
  cases typed with
  | congruence stepTyped =>
      have captured : (scope "t").length = 1 :=
        Mettapedia.GSLT.LanguageDef.CaptureScope.ScopedHasType.captureDepth_length sorted.typed.left
          (by decide +kernel)
      have read : (scope "t").length = binders.length :=
        Mettapedia.GSLT.LanguageDef.CaptureScope.ScopedHasType.captureDepth_length stepTyped.sourceTyped
          (by simp [captureDepth, captureDepthList])
      omega

/-- **Positive**: the compiler reads `stepUnder` by the capture convention, and the rule is compilable. At
`Abs(λ.G(a))`, `t`'s value `a` is lowered from `t`'s capture to the premise's depth unchanged, `G(a)` steps to `H(a)`,
and the compiled program derives the step to `Abs(λ.H(a))`. -/
theorem stepUnder_lowers : Compilable steppingUnder ∧ ∃ program, clausesOf steppingUnder [] = .ok program ∧
    Step RelationEnv.empty steppingUnder closedUnder (.apply "Abs" [.lambda none (.apply "H" [atom "a"])]) ∧
    Derives (premiseRelations RelationEnv.empty steppingUnder) program stepRelation (encode closedUnder)
      (encode (.apply "Abs" [.lambda none (.apply "H" [atom "a"])])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf steppingUnder [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty steppingUnder closedUnder
      (.apply "Abs" [.lambda none (.apply "H" [atom "a"])]) := by
    have listed : (.apply "Abs" [.lambda none (.apply "H" [atom "a"])] : Pattern) ∈
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt RelationEnv.empty steppingUnder 2 closedUnder).map (·.2) := by
      decide +kernel
    obtain ⟨⟨witness, _⟩, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨witness, Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepValid_of_mem_stepsAt RelationEnv.empty steppingUnder
      member⟩
  exact ⟨compilable_iff_check.mpr (by decide_cbv), program, computed, stepped, (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-- **Negative**: `Abs(λ.G(#0))` takes no step: `#0` names `Abs`'s binder, which lowering `t`'s value to the premise's
depth would leave, so the premise has no instance, and `gToH` does not match at the root. The compiled program derives
no step from it either. -/
theorem stepUnder_refuses_binder_use {program : List DemandTransformation.Clause}
    (computed : clausesOf steppingUnder [] = .ok program) :
    (∀ t, ¬ Step RelationEnv.empty steppingUnder boundUnder t) ∧
      ∀ w, ¬ Derives (premiseRelations RelationEnv.empty steppingUnder) program stepRelation (encode boundUnder) w := by
  have none_ : ∀ t, ¬ Step RelationEnv.empty steppingUnder boundUnder t := by
    intro t stepped
    rw [Mettapedia.OSLF.MeTTaIL.ReferenceStep.step_iff_mem_of_enough (fuel := 1) (by decide +kernel)] at stepped
    have empty : (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt RelationEnv.empty steppingUnder 1
        boundUnder).map (·.2) = [] := by decide +kernel
    rw [empty] at stepped
    exact List.not_mem_nil stepped
  refine ⟨none_, fun w derived => ?_⟩
  obtain ⟨t, -, step⟩ := (derives_step_iff (empty_dataRows _)
    (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
    (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mp derived
  exact none_ t step

/-- **Positive**: under one declared binder the step is at `t`'s capture, where the premise is typed under the
declared binder: the rule is well-formed and compilable. At `Abs(λ.G(#0))` the source is `G(#0)` as it was captured,
it steps to `H(#0)`, and the compiled program derives the step to `Abs(λ.H(#0))`. -/
theorem stepUnderScoped_steps : WellFormed [] steppingUnderScoped ∧ Compilable steppingUnderScoped ∧
    ∃ program, clausesOf steppingUnderScoped [] = .ok program ∧
      Step RelationEnv.empty steppingUnderScoped boundUnder (.apply "Abs" [.lambda none (.apply "H" [.bvar 0])]) ∧
      Derives (premiseRelations RelationEnv.empty steppingUnderScoped) program stepRelation (encode boundUnder)
        (encode (.apply "Abs" [.lambda none (.apply "H" [.bvar 0])])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf steppingUnderScoped [] = .ok program := ⟨_, rfl⟩
  have stepped : Step RelationEnv.empty steppingUnderScoped boundUnder
      (.apply "Abs" [.lambda none (.apply "H" [.bvar 0])]) := by
    have listed : (.apply "Abs" [.lambda none (.apply "H" [.bvar 0])] : Pattern) ∈
        (Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepsAt RelationEnv.empty steppingUnderScoped 2 boundUnder).map
          (·.2) := by
      decide +kernel
    obtain ⟨⟨witness, _⟩, member, rfl⟩ := List.mem_map.mp listed
    exact ⟨witness, Mettapedia.OSLF.MeTTaIL.ReferenceStep.stepValid_of_mem_stepsAt RelationEnv.empty
      steppingUnderScoped member⟩
  exact ⟨wellFormed_of_check (by decide_cbv), compilable_iff_check.mpr (by decide_cbv), program, computed, stepped,
    (derives_step_iff (empty_dataRows _)
      (LanguageOpenRows.of_closed (by decide) (by decide) (by decide)).rules (clausesOf_spec computed).1
      (StepPremises.splicesClose_of_within (by decide) _) (by decide)).mpr ⟨_, rfl, stepped⟩⟩

/-! ## Equations under binding declarations -/

/-- The restriction `ν.P`, binding a name in a process. -/
def nuRule : GrammarRule :=
  { label := "Nu", category := "Proc", params := [.abstraction "body" (.arrow (.base "Name") (.base "Proc"))],
    syntaxPattern := [] }

/-- The declaration of the exchange: `P` receives the two restricted names as `#0, #1` on the left and as `#1, #0`
on the right. -/
def exchangeDeclaration : RuleBindingSpec where
  dependencies := [("P", [.base "Name", .base "Name"])]
  occurrences := [⟨"P", .left, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩, ⟨"P", .right, [0, 0, 0, 0], [.bvar 1, .bvar 0]⟩]

/-- `ν.ν.P = ν.ν.P` under `exchangeDeclaration`: the exchange of two restrictions. -/
def restrictionExchange : Equation where
  name := "restrictionExchange"
  typeContext := [("P", .base "Proc")]
  premises := []
  left := .apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.fvar "P")])]
  right := .apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.fvar "P")])]
  bindings := some exchangeDeclaration

def exchangingRestrictions : LanguageDef.Source :=
  { LanguageDef.Source.empty "exchangingRestrictions" with
    types := [{ name := "Proc" }, { name := "Name" }], terms := [nuRule], equations := [restrictionExchange] }

/-- **Positive**: the exchange is read under its declaration, outside the ordinary matcher's reading. It is
well-formed and compilable, decided by the checkers: both orientations are typed against the declaration at `Proc`,
and the clauses under the declaration read both, their one occurrence a renaming. So its clauses are computed, for
every supply. -/
theorem exchangingRestrictions_total :
    Mettapedia.GSLT.LanguageDef.EquationSemantics.readsRaw restrictionExchange = false ∧
      WellFormed [] exchangingRestrictions ∧ Compilable exchangingRestrictions ∧
      ∀ supply, ∃ program, clausesOf exchangingRestrictions supply = .ok program := by
  have wellFormed : WellFormed [] exchangingRestrictions := wellFormed_of_check (by decide_cbv)
  have compilable : Compilable exchangingRestrictions := compilable_iff_check.mpr (by decide_cbv)
  exact ⟨by decide, wellFormed, compilable, clausesOf_total wellFormed compilable⟩

/-- The declaration of the exchange beside a rest: `P` as in `exchangeDeclaration`, the rest depending on no bound
name. -/
def besideRestDeclaration : RuleBindingSpec where
  dependencies := [("P", [.base "Name", .base "Name"]), ("rest", [])]
  occurrences := [⟨"P", .left, [0, 0, 0, 0, 0], [.bvar 0, .bvar 1]⟩,
    ⟨"P", .right, [0, 0, 0, 0, 0], [.bvar 1, .bvar 0]⟩]

/-- `{ν.ν.P, ...rest} = {ν.ν.P, ...rest}` under `besideRestDeclaration`: the exchange of two restrictions beside the
rest of a soup. -/
def exchangeBesideRest : Equation where
  name := "exchangeBesideRest"
  typeContext := [("P", .base "Proc"), ("rest", .collection .hashBag (.base "Proc"))]
  premises := []
  left := .collection .hashBag [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.fvar "P")])]] (some "rest")
  right := .collection .hashBag [.apply "Nu" [.lambda none (.apply "Nu" [.lambda none (.fvar "P")])]] (some "rest")
  bindings := some besideRestDeclaration

def exchangingBesideRest : LanguageDef.Source :=
  { exchangingRestrictions with name := "exchangingBesideRest", equations := [exchangeBesideRest] }

/-- **Negative**: the exchange beside a rest is typed against its declaration, so its forward orientation has
clauses; but the clauses under a declaration read no side with a rest, so the compiler refuses it by name. -/
theorem exchangeBesideRest_refused :
    EquationRules.orientationEmitted exchangingBesideRest exchangeBesideRest .forward = true ∧
      EquationRules.orientationDeclaredReads exchangeBesideRest .forward = false ∧
      clausesOf exchangingBesideRest [] = .error (.declaredBinding "exchangeBesideRest") :=
  ⟨by decide +kernel, by decide +kernel, eq_error_of_refusalOf (by decide +kernel)⟩

/-- **Negative**: the exchange beside a rest is well-formed, its declared names distinct, and it is not compilable:
the clauses under its declaration do not read its forward orientation, which has clauses. -/
theorem exchangeBesideRest_not_compilable :
    WellFormed [] exchangingBesideRest ∧ ¬ Compilable exchangingBesideRest := by
  refine ⟨wellFormed_of_check (by decide_cbv), fun compilable => ?_⟩
  obtain ⟨emitted, unread, -⟩ := exchangeBesideRest_refused
  have reads := (compilable.equations _ List.mem_cons_self).declared (by decide +kernel) .forward emitted
  rw [unread] at reads
  cases reads

/-- `ν.ν.P ~> ν.ν.P`, `P` receiving the two restricted names swapped on the right: a rule under the declaration of the
exchange. -/
def swapRestrictions : RewriteRule where
  name := "swapRestrictions"
  typeContext := [("P", .base "Proc")]
  premises := []
  left := restrictionExchange.left
  right := restrictionExchange.right
  bindings := restrictionExchange.bindings

def swappingRestrictions : LanguageDef.Source :=
  { exchangingRestrictions with name := "swappingRestrictions", equations := [], rewrites := [swapRestrictions] }

/-- **Negative**: a rule whose binding declaration is not the capture convention is refused by name, since its
compiled triple reads it by the capture convention; it is not compilable. -/
theorem swappingRestrictions_not_compilable :
    clausesOf swappingRestrictions [] = .error (.declaredBinding "swapRestrictions") ∧
      ¬ Compilable swappingRestrictions :=
  ⟨eq_error_of_refusalOf (by decide_cbv), fun compilable =>
    absurd ((compilable.rules _ List.mem_cons_self).byCapture rfl) (by decide_cbv)⟩

/-- `ν.(M) = ν.(M)` with a declared binding dependency of `M`, over no grammar. -/
def declared : Equation where
  name := "declared"
  typeContext := [("M", .base "T")]
  premises := []
  left := .apply "nu" [.lambda none (.fvar "M")]
  right := .apply "nu" [.lambda none (.fvar "M")]
  bindings := some { dependencies := [("M", [.base "T"])] }

def declaring : LanguageDef.Source := { LanguageDef.Source.empty "declaring" with equations := [declared] }

/-- **Negative**: over no grammar, the root `nu` of the sides determines no sort, so no orientation of the equation is
typed: the compiler refuses it as untyped, the presentation does not validate, and it is not compilable. -/
theorem declaring_untyped : clausesOf declaring [] = .error (.equationUntyped "declared") ∧
    (∀ signatures, ¬ WellFormed signatures declaring) ∧ ¬ Compilable declaring :=
  ⟨eq_error_of_refusalOf (by decide), fun _ wellFormed => absurd wellFormed.valid (by decide_cbv),
    fun compilable => absurd (compilable_iff_check.mp compilable) (by decide_cbv)⟩

/-! ## Equations the compiler does not read -/

/-- `λ.a = λ.b`: both sides are binders. -/
def binderSides : Equation where
  name := "binderSides"
  typeContext := []
  premises := []
  left := .lambda none (atom "a")
  right := .lambda none (atom "b")

def bindingBoth : LanguageDef.Source :=
  { LanguageDef.Source.empty "bindingBoth" with
    types := [{ name := "T" }], terms := [constant "a" "T", constant "b" "T"], equations := [binderSides] }

/-- **Negative**: neither side of `λ.a = λ.b` determines its sort, so no orientation of it is typed at a sort its sides
determine. It is well-formed, the sorted theory reading it at no sort; the compiler, which compiles no equation to no
generator, refuses it, and it is not compilable. -/
theorem binderSides_not_compilable : clausesOf bindingBoth [] = .error (.equationSort "binderSides") ∧
    WellFormed [] bindingBoth ∧ ¬ Compilable bindingBoth := by
  refine ⟨eq_error_of_refusalOf (by decide), wellFormed_of_check (by decide_cbv), fun compilable => ?_⟩
  obtain ⟨_, emitted⟩ := (compilable.equations _ List.mem_cons_self).emitted
  have none_ : Mettapedia.GSLT.LanguageDef.EquationSortInference.candidates bindingBoth binderSides = [] := by
    decide
  simp [EquationRules.orientationEmitted, EquationSorts.orientationSorts, none_] at emitted

/-! ## Rules outside the compiler or the sorted theory -/

/-- `Fresh(n, m) ~> m` when `n` is fresh in `{...m}`, `m` bound as a whole value. -/
def freshWhole : RewriteRule where
  name := "freshWhole"
  typeContext := []
  premises := [.freshness { varName := "n", term := .collection .hashBag [] (some "m") }]
  left := .apply "Fresh" [.fvar "n", .fvar "m"]
  right := .fvar "m"

def testingWhole : LanguageDef.Source := { LanguageDef.Source.empty "testingWhole" with rewrites := [freshWhole] }

/-- **Negative**: a freshness test splicing a rest bound as a whole value is refused, and it is not compilable: the
test is not matched again, so the value need not be a bag. -/
theorem freshWhole_not_compilable : clausesOf testingWhole [] = .error (.premises "freshWhole") ∧
    ¬ Compilable testingWhole :=
  ⟨eq_error_of_refusalOf (by decide), fun compilable =>
    absurd (compilable.rules _ List.mem_cons_self).freshTests (by decide_cbv)⟩

/-- `Step(m) ~> y` when `{...m} ~> y`, `m` bound as a whole value. -/
def sourceWhole : RewriteRule where
  name := "sourceWhole"
  typeContext := []
  premises := [.congruence (.collection .hashBag [] (some "m")) (.fvar "y")]
  left := .apply "Step" [.fvar "m"]
  right := .fvar "y"

def steppingWhole : LanguageDef.Source := { LanguageDef.Source.empty "steppingWhole" with rewrites := [sourceWhole] }

/-- **Negative**: a step premise whose source splices a rest bound as a whole value is refused, and it is not
well-formed: the source reads a rest no matching bound to a bag. -/
theorem sourceWhole_not_wellFormed : clausesOf steppingWhole [] = .error (.premises "sourceWhole") ∧
    ∀ signatures, ¬ WellFormed signatures steppingWhole := by
  refine ⟨eq_error_of_refusalOf (by decide), fun _ wellFormed => ?_⟩
  obtain ⟨_, _, sorted⟩ := (wellFormed.rules _ List.mem_cons_self).sorted
  exact absurd sorted.flows (by decide_cbv)

/-- `Drop ~> {...r}`, `r` bound by nothing. -/
def unboundRest : RewriteRule where
  name := "unboundRest"
  typeContext := [("r", .collection .hashBag (.base "T"))]
  premises := []
  left := atom "Drop"
  right := .collection .hashBag [] (some "r")

def droppingUnbound : LanguageDef.Source := { LanguageDef.Source.empty "droppingUnbound" with rewrites := [unboundRest] }

/-- **Negative**: a rule whose right side splices a rest nothing binds is refused, and it is not well-formed: no
instance binds its variable. -/
theorem unboundRest_not_wellFormed : clausesOf droppingUnbound [] = .error (.restOfResult "unboundRest") ∧
    ∀ signatures, ¬ WellFormed signatures droppingUnbound := by
  refine ⟨eq_error_of_refusalOf (by decide), fun _ wellFormed => ?_⟩
  obtain ⟨_, _, sorted⟩ := (wellFormed.rules _ List.mem_cons_self).sorted
  exact absurd (sorted.declaredBound ("r", .collection .hashBag (.base "T")) (by decide)) (by decide_cbv)

/-! ## A well-formed, compilable calculus -/

/-- **The ρ-calculus is well-formed**, read from its module source with its inferred sorts, decided by the checker
(`WellFormedCheck.wellFormed_of_check`): `Comm` and `ParCong` match sorted at `Proc` over the closed contexts, and
`QuoteDrop` matches sorted at its typings. -/
theorem rho_wellFormed : WellFormed [] rho := wellFormed_of_check (by decide_cbv)

/-- **The compiler reads the ρ-calculus**, decided by the checker: its premises read canonical patterns, its rules are
read by the capture convention, and `QuoteDrop` is typed forward at `Name` and binds its variable. -/
theorem rho_compilable : Compilable rho := compilable_iff_check.mpr (by decide_cbv)

/-- **Totality applies to the ρ-calculus**: its clauses are computed, for every supply. -/
theorem rho_total (supply : List String) : ∃ program, clausesOf rho supply = .ok program :=
  clausesOf_total rho_wellFormed rho_compilable supply

section
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (leftByCapture matchRule)

def pairUnderTwo (x y : Pattern) : Pattern :=
  .lambda none (.lambda none (.apply "Pair" [x,y]))

def permutedPair (second : List Pattern) : RewriteRule where
  name := "repeatedUnderTwo"
  typeContext := [("x",.base "Term")]
  premises := []
  left := pairUnderTwo (.fvar "x") (.fvar "x")
  right := .apply "Ok" []
  bindings := some {
    dependencies := [("x",[.base "Term",.base "Term"])]
    occurrences := [⟨"x",.left,[0,0,0],[.bvar 1,.bvar 0]⟩,
                    ⟨"x",.left,[0,0,1],second⟩] }

/-- Consistently exchanging the two dependencies permits a direct match. -/
theorem repeated_permuted_spine_matches :
    let r := permutedPair [.bvar 1,.bvar 0]
    leftByCapture r = true ∧ DirectLeftMatching.admits r = true ∧
      matchRule r (pairUnderTwo (.bvar 0) (.bvar 0)) = [[("x",.bvar 0)]] := by
  decide +kernel

/-- At the same depth two different spines can read the same raw index
differently. A genuinely matching pair then has different raw indices. -/
theorem differing_spines_require_contextual_matching :
    let r := permutedPair [.bvar 0,.bvar 1]
    leftByCapture r = false ∧ DirectLeftMatching.admits r = false ∧
      matchPattern r.left (pairUnderTwo (.bvar 0) (.bvar 0)) = [[("x",.bvar 0)]] ∧
      matchRule r (pairUnderTwo (.bvar 0) (.bvar 0)) = [] ∧
      matchRule r (pairUnderTwo (.bvar 0) (.bvar 1)) = [[("x",.bvar 0)]] := by
  decide +kernel

end

end Mettapedia.GSLT.Compilation.Uniform.TotalityControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.clausesOf_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.compile_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.wellFormed_step_iff_typed
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.wellFormed_reach_iff
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.triple_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.declaredTriple_some
#print axioms Mettapedia.GSLT.Compilation.Uniform.Totality.declaredConverse_some
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck.wellFormed_of_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck.compilable_iff_check
#print axioms Mettapedia.GSLT.Compilation.Uniform.WellFormedCheck.not_wellFormed_of_refutes
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.takingWhole_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.splittingVector_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.askingUnder_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.hidingFresh_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.collapseBackward_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.collapsingSoups_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.substituting_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.substituting_needs_lowering
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.substituting_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.substituting_refuses_binder_use
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.stepInPlace_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.premiseStepDepths
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.stepUnder_not_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.stepUnder_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.stepUnder_refuses_binder_use
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.stepUnderScoped_steps
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.exchangingRestrictions_total
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.exchangeBesideRest_refused
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.exchangeBesideRest_not_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.swappingRestrictions_not_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.declaring_untyped
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.binderSides_not_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.freshWhole_not_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.sourceWhole_not_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.unboundRest_not_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.rho_wellFormed
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.rho_compilable
#print axioms Mettapedia.GSLT.Compilation.Uniform.TotalityControls.rho_total
