module

public import Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
public import Mettapedia.GSLT.Compilation.Correctness.JointCompilation

/-!
# Residual relation controls

The examples separate a test at a particular premise from unification,
from a test moved to the end of the row and from a test of the binder
display label. Each example uses the core pattern and relation types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResidualQueries

open Mettapedia.OSLF.MeTTaIL Syntax RuleBinding CoreReduction OrderedQueries

set_option maxRecDepth 8192

namespace Controls

open ScopedPremiseCorrespondence.ToTransform (enumerate queryResults)
open ReferenceStep (Inputs Frame)

def row : RewriteRule :=
  ⟨"Separate",[("X",.base "Term")],[.freshness ⟨"a",.fvar "X"⟩],.fvar "X",.fvar "X",
    some ⟨[("X",[])],[]⟩⟩

def source : CoreLanguageDef :=
  CoreLanguageDef.ofResolved (LanguageDef.Source.ofRows "Apart" [.plain "Term"] [] [] [row])
    (by decide +kernel)

def runScoped (l : CoreLanguageDef) (s : Pattern) : List Pattern :=
  (enumerate (l.compile .empty) 1 (.inl (.step s))).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

theorem literal :
    source.language.rewrites.map (·.premises) =
      [[.relationQuery "###a" [.fvar "X"]]] ∧
    source.reductsUsing .empty 1 (.fvar "a") = [] ∧
    source.reductsUsing .empty 1 (.fvar "b") = [.fvar "b"] ∧
    runScoped source (.fvar "a") = [] ∧
    runScoped source (.fvar "b") = [.fvar "b"] := by
  decide +kernel

/-- The same text can be written by a user as an ordinary relation.
Its namespace must therefore travel with the issued declaration. -/
def authored : CoreLanguageDef := CoreLanguageDef.ofResolved source.language (resolved_of_core source.core)

theorem distinct_meanings :
    source.language = authored.language ∧ source.namespaceWidth = 3 ∧ authored.namespaceWidth = 5 ∧
    runScoped source (.fvar "b") = [.fvar "b"] ∧ runScoped authored (.fvar "b") = [] := by
  decide +kernel

/-- Canonical binding alone is insufficient to pass the public core
test. A pending surface guard has no intrinsic syntax witness. -/
theorem unresolved_guard :
    isResolved source.presentation = true ∧ isCore source.presentation = false ∧
    isCore source.language = true ∧
    ¬ ∃ q : Condition, q.premise = .forAll "xs" "x" (.freshness ⟨"x",.fvar "X"⟩) := by
  rw [Condition.representable]
  decide +kernel

theorem namespace_essential :
    ¬ ∃ execute : LanguageDef.Source → List Pattern,
      ∀ c : CoreLanguageDef, execute c.language = runScoped c (.fvar "b") := by
  rintro ⟨execute,exactAt⟩
  have wrong := (exactAt source).symm.trans
    ((congrArg execute distinct_meanings.1).trans (exactAt authored))
  rw [distinct_meanings.2.2.2.1,distinct_meanings.2.2.2.2] at wrong
  contradiction

/-- An authored relation may start with the entire previous prefix.
A law guarded under a quantifier also participates in the reservation. -/
def mixed : LanguageDef.Source :=
  LanguageDef.Source.ofRows "Mixed" [.plain "Term"] []
    [⟨"Law",row.typeContext,[.forAll "X" "p" (.relationQuery "######a" [.fvar "p"]),
      .forAll "X" "p" (.freshness ⟨"a",.fvar "p"⟩)],row.left,row.right,row.bindings⟩]
    [{row with premises := .relationQuery "###a" [] :: row.premises}]

theorem separated_labels :
    width mixed = 8 ∧ read? (width mixed) "######a" = none ∧
    read? (width mixed) "###a" = none ∧ read? (width mixed) "eq" = none ∧
    ((language (width mixed) mixed).equations.map (·.premises)) =
      [[.forAll "X" "p" (.relationQuery "######a" [.fvar "p"]),
        .forAll "X" "p" (.relationQuery "########a" [.fvar "p"])]] := by
  decide +kernel

def bag (values : List Pattern) : Pattern := .collection .hashBag values none
def two := bag [.apply "Unit" [],.apply "Unit" []]

theorem input_only :
    Engine.relationQueryStep (table (.fvar "a")) source.language [] "###a" [.fvar "b"] =
      [[("b",.fvar "b")]] ∧
    query source.language [] "###a" (.fvar "b") (.fvar "a") = [[]] ∧
    Engine.relationQueryStep (table (.fvar "a")) source.language [] "###a" [two] = [[],[]] ∧
    query source.language [] "###a" two (.fvar "a") = [[]] := by
  decide +kernel

/-- Merely changing the tag changes what the generic validator treats
as an output. Validation must run on the original presentation first. -/
theorem invalid_source :
    let validate (p : Premise) := LanguageDef.Source.validateRulePatterns "bad" []
      [("X",.base "Term")] [p] (.apply "Unit" []) (.fvar "X")
    let p := Premise.freshness ⟨"a",.fvar "X"⟩
    (validate p).isEmpty = false ∧ (validate (lower 3 p)).isEmpty = true := by
  decide +kernel

theorem capture_site :
    let p := Premise.freshness ⟨"a",.lambda none (.fvar "X")⟩
    let frame (q : Premise) := Inputs.schematic.sitesOf (.apply "Unit" []) [q]
    Match.captureDepth "X" 0 (frame p) = none ∧
    Match.captureDepth "X" 0 (frame (lower 3 p)) = some 1 ∧
    Match.captureDepth "X" 0 (frame (Scoped.captureSite 3 (lower 3 p))) = none := by
  decide +kernel

/-- A scoped name may designate a local slot. An unavailable movement
of scope or a non-name operand cannot be treated as success. -/
def fires (frame : Frame) (operand : Pattern) (subject : Pattern) : Bool :=
  let x := Scoped.operand frame "a"
  let t := Scoped.expression frame subject
  !(queryResults (Scoped.table 3 (fun _ _ => [])) "###a" [("a",operand)] (Scoped.columns x t)).isEmpty

theorem scoped_operands :
    let here : Frame := ⟨.fvar "a",none,0⟩
    let below : Frame := ⟨.lambda none (.fvar "a"),none,0⟩
    fires here (.bvar 0) (.lambda none (.bvar 0)) = true ∧
    fires here (.bvar 0) (.lambda none (.bvar 1)) = false ∧
    fires here (.fvar "a") (.bvar 0) = true ∧
    fires here (.apply "Unit" []) (.fvar "b") = false ∧
    fires below (.bvar 0) (.fvar "b") = false ∧
    fires below (.bvar 1) (.fvar "b") = true := by
  decide +kernel

/-- Every quantified parameter shadows the corresponding incoming
binding. The clause leaves the outer environment intact. -/
def nested : CoreLanguageDef :=
  CoreLanguageDef.ofResolved {source.language with «rewrites» := [{row with premises := [
    .forAll "X" "a" (.forAll "a" "a" (.freshness ⟨"a",.fvar "X"⟩))]}]} (by decide +kernel)

/-- The telescope retains duplicate parameter spellings in order.
Only the innermost scope supplies the name at the leaf. -/
theorem telescope :
    let tests := nested.rewrites.flatMap (·.conditions)
    tests.map (·.members) = [[("X","a"),("a","a")]] ∧
    tests.map (·.call) = [.inr (.inr (key nested.namespaceWidth "a",[.fvar "X"]))] := by
  decide +kernel

theorem quantified :
    runScoped nested (bag [bag [.fvar "a"]]) = [] ∧
    runScoped nested (bag [bag []]) = [bag [bag []]] ∧
    runScoped nested (bag [.fvar "a"]) = [] := by
  decide +kernel

/-- An authored relation is still allowed to supply an operand. Moving
the test across the call would change the outcome. -/
def provides : Engine.RelationEnv where
  tuples _ _ := [[.fvar "b"], [.fvar "c"], [.fvar "c"]]

def sequence (early : Bool) : LanguageDef.Source :=
  let guard := Premise.freshness ⟨"a",.fvar "X"⟩
  let supply := Premise.relationQuery "###a" [.fvar "a"]
  {source.language with «rewrites» := [{row with
    right := .fvar "a", typeContext := ("a",.base "Term") :: row.typeContext,
    bindings := some ⟨[("a",[]),("X",[])],[]⟩,
    premises := if early then [guard,supply] else [supply,guard]}]}

def ordered (early : Bool) : List Pattern :=
  let c := CoreLanguageDef.ofResolved (sequence early) (by cases early <;> decide +kernel)
  (enumerate (c.compile provides) 1 (.inl (.step (.fvar "b")))).filterMap fun
    | .inl (.reduced (_,t)) => some t
    | _ => none

theorem order_matters :
    ordered true = [.fvar "b",.fvar "c",.fvar "c"] ∧ ordered false = [.fvar "c",.fvar "c"] := by
  decide +kernel

/-- Duplicate presentations of each of the two closed fields turn
one success into four. The ordinary query reader has no such policy
for a local observation, which is why level_exact needs its hypothesis. -/
def shown (present : Pattern → List Pattern) : Nat :=
  let f : Frame := ⟨.fvar "X",none,0⟩
  let cols := Scoped.columns (Scoped.operand f "a") (Scoped.expression f (.fvar "b"))
  (ScopedSearch.query (source.compile .empty) present "###a" [] cols).length

theorem duplicate :
    shown (fun x => [x]) = 1 ∧ shown (fun x => [x,x]) = 4 ∧ shown (fun _ => []) = 0 := by
  decide +kernel


open Mettapedia.GSLT.LanguageDef.EquationSemantics
open ContextualStep

def wrap (label atom : String) : Pattern := .apply label [.fvar atom]

def equation : Equation :=
  ⟨"Change",row.typeContext,row.premises,wrap "Before" "X",wrap "After" "X",row.bindings⟩

def constructor (label : String) : GrammarRule :=
  {label, category := "Term", params := [.simple "t" (.base "Term")],
    syntaxPattern := [.terminal label,.nonTerminal "t"]}

def conditional : CoreLanguageDef :=
  CoreLanguageDef.ofResolved (LanguageDef.Source.ofRows "Change" [.plain "Term"] [constructor "Before",constructor "After"]
    [equation] []) (by decide +kernel)

theorem orientations :
    let holds := EquationInstanceAt (base conditional.namespaceWidth .empty) conditional.language 0
    holds (wrap "Before" "b") (wrap "After" "b") ∧
    holds (wrap "After" "b") (wrap "Before" "b") ∧
    ¬holds (wrap "Before" "a") (wrap "After" "a") := by
  dsimp only
  have test (s t : Pattern) :
      EquationInstanceAt (base conditional.namespaceWidth .empty) conditional.language 0 s t ↔
        EquationInstanceAt (engineBasePremises .empty) conditional.presentation 0 s t := by
    unfold conditional
    rw [CoreLanguageDef.presentation_ofResolved]
    exact instanceAt_iff .empty (by decide +kernel) _ _ _
  simp only [test]
  have present : equation ∈ conditional.presentation.equations := List.mem_singleton_self _
  have ok : PremisesAt (engineBasePremises .empty) conditional.presentation 0
      [("X",.fvar "b")] equation.premises [("X",.fvar "b")] :=
    .cons (.freshness (by decide +kernel)) (.nil _)
  have raw : readsRaw equation := by decide +kernel
  have plain : keepsPlace equation := by decide +kernel
  refine ⟨.forward present raw (by decide +kernel) ok (by decide +kernel) plain,
    .reverse present raw (by decide +kernel) ok (by decide +kernel) plain,?_⟩
  intro step
  cases step with
  | forward m _ matched tests _ _ =>
    change List.Mem _ [equation] at m
    cases List.mem_singleton.mp m
    have one : Match.matchPattern equation.left (wrap "Before" "a") = [[("X",.fvar "a")]] :=
      by decide +kernel
    rw [one] at matched
    cases List.mem_singleton.mp matched
    change PremisesAt _ _ _ _ [.freshness ⟨"a",.fvar "X"⟩] _ at tests
    cases tests with
    | cons h _ =>
      cases h with
      | freshness result =>
        have none : engineBasePremises .empty conditional.presentation [("X",.fvar "a")]
            (.freshness ⟨"a",.fvar "X"⟩) = [] := by decide +kernel
        rw [none] at result
        cases result
  | reverse m _ matched _ _ _ =>
    change List.Mem _ [equation] at m
    cases List.mem_singleton.mp m
    have none : Match.matchPattern equation.right (wrap "Before" "a") = [] := by decide +kernel
    rw [none] at matched
    cases matched
  | moving m moved _ _ _ _ =>
    change List.Mem _ [equation] at m
    cases List.mem_singleton.mp m
    exact Bool.eq_false_iff.mp moved plain
  | declared m notRaw _ =>
    change List.Mem _ [equation] at m
    cases List.mem_singleton.mp m
    exact Bool.eq_false_iff.mp notRaw raw

def sideResults (dir : ScopedEquationExecution.Orientation) (s : Pattern) : List Pattern :=
  let lib := conditional.library .empty
  lib.laws.flatMap fun a => ConditionalSearch.outputs lib.image [] ScopedSearch.unchanged 1 0 s (a.atSide dir)

theorem executable_equations :
    sideResults .forward (wrap "Before" "b") = [wrap "After" "b"] ∧
    sideResults .reverse (wrap "After" "b") = [wrap "Before" "b"] ∧
    sideResults .forward (wrap "Before" "a") = [] ∧
    sideResults .reverse (wrap "After" "a") = [] := by
  decide +kernel

def abstracted (label : String) (value : Pattern) := Pattern.apply label [.lambda none value]

def binder (label : String) : GrammarRule :=
  {label, category := "Term", params := [.abstraction "t" (.arrow (.base "Term") (.base "Term"))],
    syntaxPattern := [.terminal label,.nonTerminal "t"]}

def bodyRule : RewriteRule :=
  {row with
    name := "Move"
    left := abstracted "L" (.fvar "X")
    right := abstracted "R" (.fvar "X")
    bindings := some ⟨[("X",[.base "Term"])],
      [⟨"X",.left,[0,0],[.bvar 0]⟩,⟨"X",.right,[0,0],[.bvar 0]⟩]⟩}

def bindingProgram : CoreLanguageDef :=
  CoreLanguageDef.ofResolved (LanguageDef.Source.ofRows "Binder" [.plain "Term"] [binder "L",binder "R"]
    [⟨"Across",bodyRule.typeContext,bodyRule.premises,bodyRule.left,bodyRule.right,bodyRule.bindings⟩]
    [bodyRule]) (by decide +kernel)

def cross (dir : ScopedEquationExecution.Orientation) (s : Pattern) : List Pattern :=
  let lib := bindingProgram.library .empty
  lib.laws.flatMap fun a => ConditionalSearch.outputs lib.image [] ScopedSearch.unchanged 1 0 s (a.atSide dir)

/-- A declaration under a binder reads a closure at its own argument
spine. Its local reference is allowed. A free occurrence of the tested
atom still prevents the rule and both equation orientations. -/
theorem declared_closure :
    runScoped bindingProgram (abstracted "L" (.bvar 0)) = [abstracted "R" (.bvar 0)] ∧
    runScoped bindingProgram (abstracted "L" (.fvar "a")) = [] ∧
    cross .forward (abstracted "L" (.bvar 0)) = [abstracted "R" (.bvar 0)] ∧
    cross .reverse (abstracted "R" (.bvar 0)) = [abstracted "L" (.bvar 0)] ∧
    cross .forward (abstracted "L" (.fvar "a")) = [] ∧
    cross .reverse (abstracted "R" (.fvar "a")) = [] := by
  decide +kernel

/-- An external row cannot turn a failed private test into a success.
Ordinary public relations still see every supplied copy. -/
theorem later_inputs :
    let request := [Pattern.fvar "a",.fvar "a"]
    let forged : RelationReads.Use := ⟨"###a",request,Scoped.reply⟩
    let provider := (source.compile .empty).query
    let publicRows : List RelationReads.Use := [forged,forged]
    (RelationReads.extend ⟨provider⟩ publicRows).tuples "###a" request =
      [Scoped.reply,Scoped.reply] ∧
    JointDerivation.Reply.provide source.presentation provider publicRows "###a" request = [] ∧
    JointDerivation.Reply.provide authored.presentation (authored.compile .empty).query
      publicRows "###a" request = [Scoped.reply,Scoped.reply] := by
  decide +kernel

#print axioms distinct_meanings
#print axioms namespace_essential
#print axioms unresolved_guard
#print axioms telescope
#print axioms declared_closure
#print axioms later_inputs
#print axioms executable_equations
#print axioms orientations
#print axioms literal
#print axioms separated_labels
#print axioms input_only
#print axioms invalid_source
#print axioms capture_site
#print axioms scoped_operands
#print axioms quantified
#print axioms order_matters
#print axioms duplicate

end Controls

end Mettapedia.GSLT.Compilation.Correctness.ResidualQueries
