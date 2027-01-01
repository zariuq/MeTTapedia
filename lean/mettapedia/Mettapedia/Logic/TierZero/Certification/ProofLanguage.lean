module

public import Mettapedia.OSLF.Framework.FiniteModelDeclared
public import Mettapedia.Logic.TierZero.Certification.Signature

/-!
# Languages of proofs: a definition, its hosts, and the checker it determines

A language of proofs is given by a **definition** (a `LanguageDef.Source`): a syntax of proof formers, and
one clause for each former. A clause asks a question about a proof built by that former, such as
`derive (Trans p q)`, and answers it by an expression over operations that the definition only
names: the union of two contexts, the sides of an equation, the test that two terms agree.

The operands of a clause are the parts of the proof it asks about. An operand may stand under binders,
and is then a function: in

    derive(Lam(a, x. b[x]))  ~>  Under(a, x. derive(b[Local(x)]))

the operand `b` is applied to the bound variable on the left and to `Local(x)` on the right.

A **host** gives the names a meaning. It is a model of the definition's constructors and binders in
some type of values (`FiniteModels.FiniteModel`, whose carrier may be infinite), and it **satisfies**
the definition when the two sides of every clause denote the same value, for all operands
(`Satisfies`). A verified checker in Lean, a program over interned terms and a symbolic evaluator are
hosts of one definition.

## What the definition determines

* **The checker is determined by the operations.** Two hosts whose operations correspond give
  corresponding answers to every question of the definition (`Corresponds.answers`), however each of
  them computes its answers; when the operations are the same functions, the answers are equal
  (`answers_eq`).
* **Running the definition computes the answer.** Replacing a question by the answer of its clause,
  wherever it stands in an expression, preserves the value in every host (`Answers`, `Rewrites`,
  `value_of_run`). A clause answers its question at all operands (`answers_instance`).
  A clause may therefore be run once on symbolic operands, ahead of any proof, and the resulting
  expression used in its place. A clause may also ask questions about the parts of a proof; run on a
  whole proof, the clauses leave an expression over the operations, and a runtime needs only these
  (`Corresponds.run`).

Categorically, the clauses are a morphism from the signature of proof formers to the terms over the
signature of operations. An algebra of operations pulls back along it to a checker, which answers each
question by its clause (`answer`), and correspondences of algebras pull back with them
(`Corresponds.answer`).

## What it means to check the proofs of a logic

A host's values may state judgments of a logic (`states`): a theorem states its sequent, and the
reading of an open proof states one judgment in each context where it is defined. Starting from
supplied judgments, the axioms and definitions of a theory, one may ask the definition's questions at
operands that state only judgments already obtained; `Obtained` is the least set of judgments reached
this way. It is the type of theorems of an LCF kernel, read off the definition instead of a program.
The definition **checks the proofs of a logic** (`Checks`) when every answer it gives at derivable
operands is derivable, one obligation for each proof former, and every rule of the logic is realized
by some questions. Then the judgments obtained are exactly the provable ones (`Checks.obtained_iff`).
For a logic given by finitary rules it is enough that the definition's questions are the instances of
the rules (`checks_ofRules`).

## What makes a runtime a kernel

A runtime represents the host's values by values of its own that state the same judgments. Once its
operations respect the representation, it is a kernel for the logic in either of two ways:

* **it runs the clauses**, and then nothing else has to be right (`Checks.running`);
* **it has steps of its own** for the proof formers, and satisfies the clauses (`Checks.runtime`).

Where operands stand under binders, they are applied to what a binder introduces, such as a fresh
variable, or to an expression built from it; these are represented one to one (`bound`).

Controls (`Controls`): a definition of even numbers checked by the host of numbers; unary words with
its two operations alone, which compute the same judgments by running it although they do not satisfy
it, and words with steps of their own, which do; a whole proof run by the clauses, inside the arguments of
operations; a clause with its operation changed, which the host of numbers does not satisfy; and a
definition that is satisfied and yet not sound for its logic.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.ProofLanguage

open Mettapedia.OSLF.MeTTaIL Mettapedia.OSLF.MeTTaIL.Syntax Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Substitution (noExplicitSubst allNoExplicitSubst)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (admittedFor)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (matchRuleAt reduct?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (captureBindingSpec spineOccurrences spineOccurrencesList)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (written arity filled fires exists_match_filled)
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.TypeTheory.JudgmentDerivation (Signature)

universe u

variable {A B : Type}

/-! ## Hosts of a definition -/

/-- The number of binders under which the question of a clause introduces each operand. -/
def depths (clause : RewriteRule) (name : String) : ℕ := (captureDepth name 0 clause.left).getD 0

/-- **The arguments to which a clause applies its operands**: those it writes, as in `b[Local(x)]`. In a clause
that writes none, an operand is applied, wherever it occurs, to the binders under which the question
introduces it. -/
def declaration (clause : RewriteRule) : RuleBindingSpec :=
  clause.bindings.getD (captureBindingSpec clause fun name => List.replicate (depths clause name) (.base ""))

/-- The value of a clause's question at the given operands. -/
def question (host : FiniteModel A) (clause : RewriteRule) (operands : Valuation A) : A :=
  sideValue host clause (declaration clause) .left operands clause.left

/-- The value of the expression with which a clause answers. -/
def answer (host : FiniteModel A) (clause : RewriteRule) (operands : Valuation A) : A :=
  sideValue host clause (declaration clause) .right operands clause.right

/-- **A host satisfies a definition** when each clause's question and answer have the same value, for
all operands. -/
def Satisfies (host : FiniteModel A) (definition : LanguageDef.Source) : Prop :=
  ∀ clause ∈ definition.rewrites, ∀ operands : Valuation A,
    question host clause operands = answer host clause operands

/-! ### Clauses that apply operands to the binders around them -/

/-- Each operand is applied, wherever it occurs, to the outermost binders around it, as many as the question
introduces it under, in their order. -/
def aligned (clause : RewriteRule) : Bool :=
  captures clause (declaration clause) (depths clause) .left clause.left &&
    captures clause (declaration clause) (depths clause) .right clause.right

/-- Such a clause asks an ordinary question: its operands are read in the environment of the binders. -/
theorem question_of_aligned {clause : RewriteRule} (shape : aligned clause = true) (host : FiniteModel A)
    (operands : Valuation A) :
    question host clause operands = eval host (outerValuation (depths clause) operands) [] clause.left := by
  simp only [aligned, Bool.and_eq_true] at shape
  exact sideValue_of_captures host shape.1 operands

theorem answer_of_aligned {clause : RewriteRule} (shape : aligned clause = true) (host : FiniteModel A)
    (operands : Valuation A) :
    answer host clause operands = eval host (outerValuation (depths clause) operands) [] clause.right := by
  simp only [aligned, Bool.and_eq_true] at shape
  exact sideValue_of_captures host shape.2 operands

/-- Below no more binders than it depends on, an operand sees them all. -/
theorem outerValuation_of_le {depth : String → ℕ} {name : String} {values : List A}
    (within : values.length ≤ depth name) (operands : Valuation A) :
    outerValuation depth operands name values = operands name values := by
  simp only [outerValuation, Nat.sub_eq_zero_of_le within, List.drop_zero]

@[simp] theorem outerValuation_nil (depth : String → ℕ) (operands : Valuation A) (name : String) :
    outerValuation depth operands name [] = operands name [] := by
  simp only [outerValuation, List.drop_nil]

/-- The clause applies none of its operands to anything: each of them is one value. -/
def closed (clause : RewriteRule) : Bool :=
  captures clause (declaration clause) (fun _ => 0) .left clause.left &&
    captures clause (declaration clause) (fun _ => 0) .right clause.right

theorem question_of_closed {clause : RewriteRule} (shape : closed clause = true) (host : FiniteModel A)
    (operands : Valuation A) :
    question host clause operands = eval host (fun name _ => operands name []) [] clause.left := by
  simp only [closed, Bool.and_eq_true] at shape
  rw [question, sideValue_of_captures host shape.1, outerValuation_zero]

theorem answer_of_closed {clause : RewriteRule} (shape : closed clause = true) (host : FiniteModel A)
    (operands : Valuation A) :
    answer host clause operands = eval host (fun name _ => operands name []) [] clause.right := by
  simp only [closed, Bool.and_eq_true] at shape
  rw [answer, sideValue_of_captures host shape.2, outerValuation_zero]

/-! ## Running a definition -/

/-- The shape in which running a clause is evaluation: the arguments of its operands are declared at every
occurrence, in scope there, and both sides are closed. -/
def runs (clause : RewriteRule) : Bool :=
  admittedFor clause (declaration clause) && clause.left.isWellScopedAt 0 && clause.right.isWellScopedAt 0

/-- What a clause answers an expression below `ambient` variables bound outside it: the instances of its answer at
the operands at which the expression is an instance of its question. -/
def answersBelow (ambient : ℕ) (clause : RewriteRule) (asked : Pattern) : List Pattern :=
  (matchRuleAt clause (declaration clause) ambient asked).filterMap (reduct? clause (declaration clause) ambient)

/-- **A clause answers an expression**, below some number of variables bound outside it. -/
def Answers (clause : RewriteRule) (asked answered : Pattern) : Prop :=
  ∃ ambient, answered ∈ answersBelow ambient clause asked

/-- **An answer has the value of its question**, in every host that satisfies the clause and in every
environment of values for the variables bound around the expression. -/
theorem value_of_answers {host : FiniteModel A} {clause : RewriteRule}
    (satisfied : ∀ operands, question host clause operands = answer host clause operands)
    (shape : runs clause = true) (commutes : LeftCommutes host) {asked answered : Pattern}
    (step : Answers clause asked answered) (outer : List A) :
    eval host (stateValuation host) outer asked = eval host (stateValuation host) outer answered := by
  obtain ⟨_, step⟩ := step
  obtain ⟨_, matched, reduced⟩ := List.mem_filterMap.mp step
  simp only [runs, Bool.and_eq_true] at shape
  exact eval_of_scopedStep host commutes shape.1.1 shape.1.2 shape.2 satisfied matched reduced outer

/-- The question of a clause as an expression, with operands in place of its variables. Its binders have no names. -/
def questionTerm (clause : RewriteRule) (operands : String → Pattern) : Pattern :=
  filled clause (declaration clause) .left operands [] 0 clause.left.eraseBinderMetadata

/-- The answer of a clause as an expression, at the same operands. -/
def answerTerm (clause : RewriteRule) (operands : String → Pattern) : Pattern :=
  filled clause (declaration clause) .right operands [] 0 clause.right

/-- **A clause answers every instance of its question**: whatever the operands are, as terms in the context of the
binders they depend on and of the variables bound outside. -/
theorem answers_instance {clause : RewriteRule} (shape : fires clause (declaration clause) = true)
    {operands : String → Pattern} {ambient : ℕ}
    (fits : ∀ name ∈ clause.left.freeFvarNames,
      (operands name).isWellScopedAt (arity (declaration clause) name + ambient) = true) :
    Answers clause (questionTerm clause operands) (answerTerm clause operands) := by
  obtain ⟨found, matched, reduced⟩ := exists_match_filled shape fits
  exact ⟨ambient, List.mem_filterMap.mpr ⟨found, matched, reduced⟩⟩

/-- **One step of a run**: a question that stands somewhere in an expression, inside an argument, an
element of a collection or under a binder, is replaced by the answer of its clause. -/
inductive Rewrites (definition : LanguageDef.Source) : Pattern → Pattern → Prop
  | here {clause : RewriteRule} {asked answered : Pattern} : clause ∈ definition.rewrites →
      clause.premises = [] → Answers clause asked answered → Rewrites definition asked answered
  | argument (name : String) (before after : List Pattern) {part part' : Pattern} :
      Rewrites definition part part' →
      Rewrites definition (.apply name (before ++ part :: after)) (.apply name (before ++ part' :: after))
  | element (kind : CollType) (before after : List Pattern) (rest : Option String) {part part' : Pattern} :
      Rewrites definition part part' →
      Rewrites definition (.collection kind (before ++ part :: after) rest)
        (.collection kind (before ++ part' :: after) rest)
  | under (name : Option String) {body body' : Pattern} : Rewrites definition body body' →
      Rewrites definition (.lambda name body) (.lambda name body')
  | underMany (arity : ℕ) (names : List String) {body body' : Pattern} :
      Rewrites definition body body' →
      Rewrites definition (.multiLambda arity names body) (.multiLambda arity names body')

/-- **A step of a run preserves the value**, in every host that satisfies the definition and at all
values of the variables bound around it. -/
theorem value_of_rewrite {host : FiniteModel A} {definition : LanguageDef.Source}
    (satisfies : Satisfies host definition) (shape : definition.rewrites.all runs = true)
    (commutes : LeftCommutes host) {source target : Pattern} (step : Rewrites definition source target)
    (outer : List A) :
    eval host (stateValuation host) outer source = eval host (stateValuation host) outer target := by
  induction step generalizing outer with
  | here member _ step =>
    exact value_of_answers (satisfies _ member) (List.all_eq_true.mp shape _ member) commutes step outer
  | argument _ _ _ _ same | element _ _ _ _ _ same =>
    simp only [eval, evalList_eq_map, List.map_append, List.map_cons, same]
  | under _ _ same | underMany _ _ _ same => simp only [eval, same]

/-- **A run of the definition preserves the value**, in every host that satisfies it. -/
theorem value_of_run {host : FiniteModel A} {definition : LanguageDef.Source}
    (satisfies : Satisfies host definition) (shape : definition.rewrites.all runs = true)
    (commutes : LeftCommutes host) {source target : Pattern}
    (run : Relation.ReflTransGen (Rewrites definition) source target) :
    value host source = value host target := by
  induction run with
  | refl => rfl
  | tail _ step same => exact same.trans (value_of_rewrite satisfies shape commutes step [])

/-! ## Corresponding hosts -/

mutual
/-- The names of the operations in an expression. -/
def operations : Pattern → List String
  | .bvar _ | .fvar _ => []
  | .apply name arguments => name :: operationsList arguments
  | .lambda _ body => operations body
  | .multiLambda _ _ body => operations body
  | .subst body replacement => operations body ++ operations replacement
  | .collection _ elements _ => operationsList elements

def operationsList : List Pattern → List String
  | [] => []
  | pattern :: patterns => operations pattern ++ operationsList patterns
end

theorem operationsList_eq : ∀ patterns : List Pattern,
    operationsList patterns = patterns.flatMap operations
  | [] => rfl
  | pattern :: patterns => by
    simp only [operationsList, List.flatMap_cons, operationsList_eq patterns]

mutual
/-- An argument of an operand: an expression over the variables of the binders around it and the listed
operations. -/
def passes (passed : List String) (depth : ℕ) : Pattern → Bool
  | .bvar index => decide (index < depth)
  | .apply name arguments => decide (name ∈ passed) && passesList passed depth arguments
  | _ => false

def passesList (passed : List String) (depth : ℕ) : List Pattern → Bool
  | [] => true
  | pattern :: patterns => passes passed depth pattern && passesList passed depth patterns
end

/-- The clause answers with an expression over the operations `names`, and applies its operands to expressions
over the operations `passed`. -/
def expressed (names passed : List String) (clause : RewriteRule) : Bool :=
  noExplicitSubst clause.right && ((operations clause.right).all fun name => decide (name ∈ names)) &&
    (spineOccurrences (fun _ => 0) .right [] 0 clause.right).all fun entry =>
      passesList passed entry.depth
        (written clause (declaration clause) .right entry.occurrence.path entry.occurrence.name)

/-- The clause answers with an expression over the named operations, and applies its operands to bound
variables only. -/
abbrev answersWith (names : List String) : RewriteRule → Bool := expressed names []

/-- **A correspondence of hosts** on some operations: corresponding arguments go to corresponding
results. Such a relation says which values of a program represent which values of its specification.
Two functions are bound to corresponding values as soon as they agree on what a binder introduces
(`bound`), which may be all corresponding values, or only fresh variables. The operations `passed` build
the arguments of operands, and keep to what is bound. -/
structure Corresponds (relation bound : A → B → Prop) (first : FiniteModel A) (second : FiniteModel B)
    (names : List String) (passed : List String := []) : Prop where
  junk : relation first.junk second.junk
  operation : ∀ name ∈ names, ∀ {xs : List A} {ys : List B}, List.Forall₂ relation xs ys →
    relation (first.operation name xs) (second.operation name ys)
  introduced : ∀ {x : A} {y : B}, bound x y → relation x y
  passing : ∀ name ∈ passed, ∀ {xs : List A} {ys : List B}, List.Forall₂ bound xs ys →
    bound (first.operation name xs) (second.operation name ys) := by simp
  lam : ∀ {f : A → A} {g : B → B}, (∀ x y, bound x y → relation (f x) (g y)) →
    relation (first.lam f) (second.lam g)
  lamMulti : ∀ {arity : ℕ} {f : (Fin arity → A) → A} {g : (Fin arity → B) → B},
    (∀ xs ys, (∀ i, bound (xs i) (ys i)) → relation (f xs) (g ys)) →
    relation (first.lamMulti arity f) (second.lamMulti arity g)
  collectionUnit : ∀ kind, relation (first.collectionUnit kind) (second.collectionUnit kind)
  collectionJoin : ∀ kind {x x' : A} {y y' : B}, relation x y → relation x' y' →
    relation (first.collectionJoin kind x x') (second.collectionJoin kind y y')

/-- Operands of two hosts correspond when they do at corresponding arguments. -/
def OperandsCorrespond (relation bound : A → B → Prop) (first : Valuation A) (second : Valuation B) : Prop :=
  ∀ name xs ys, List.Forall₂ bound xs ys → relation (first name xs) (second name ys)

namespace Corresponds

variable {relation bound : A → B → Prop} {first : FiniteModel A} {second : FiniteModel B}
  {names passed : List String}

/-- A correspondence read from the other side. -/
theorem flip (corresponds : Corresponds relation bound first second names passed) :
    Corresponds (_root_.flip relation) (_root_.flip bound) second first names passed where
  junk := corresponds.junk
  operation name inside _ _ arguments := corresponds.operation name inside arguments.flip
  introduced := corresponds.introduced
  passing name inside _ _ arguments := corresponds.passing name inside arguments.flip
  lam agree := corresponds.lam fun x y related => agree y x related
  lamMulti agree := corresponds.lamMulti fun xs ys related => agree ys xs related
  collectionUnit := corresponds.collectionUnit
  collectionJoin kind _ _ _ _ one two := corresponds.collectionJoin kind one two

mutual
/-- What an operand is applied to is bound to corresponding values. -/
theorem argument (corresponds : Corresponds relation bound first second names passed) (left : Valuation A)
    (right : Valuation B) {xs : List A} {ys : List B} (environments : List.Forall₂ bound xs ys) :
    ∀ pattern : Pattern, passes passed xs.length pattern = true →
      bound (eval first left xs pattern) (eval second right ys pattern)
  | .bvar index, shape => by
      simp only [passes, decide_eq_true_eq] at shape
      have shape' : index < ys.length := environments.length_eq ▸ shape
      simp only [eval, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem shape, List.getElem?_eq_getElem shape',
        Option.getD_some]
      exact (List.forall₂_iff_get.mp environments).2 index shape shape'
  | .apply name arguments, shape => by
      simp only [passes, Bool.and_eq_true, decide_eq_true_eq] at shape
      simp only [eval]
      exact corresponds.passing name shape.1 (corresponds.arguments left right environments arguments shape.2)
  | .fvar _, shape | .lambda _ _, shape | .multiLambda _ _ _, shape | .subst _ _, shape
  | .collection _ _ _, shape => by simp [passes] at shape

theorem arguments (corresponds : Corresponds relation bound first second names passed) (left : Valuation A)
    (right : Valuation B) {xs : List A} {ys : List B} (environments : List.Forall₂ bound xs ys) :
    ∀ patterns : List Pattern, passesList passed xs.length patterns = true →
      List.Forall₂ bound (evalList first left xs patterns) (evalList second right ys patterns)
  | [], _ => .nil
  | pattern :: patterns, shape => by
      simp only [passesList, Bool.and_eq_true] at shape
      exact .cons (corresponds.argument left right environments pattern shape.1)
        (corresponds.arguments left right environments patterns shape.2)
end

mutual
/-- **Every expression over corresponding operations has corresponding values**, when its operands have at each of
their occurrences. -/
theorem valueAt (corresponds : Corresponds relation bound first second names passed)
    {left : List ℕ → Valuation A} {right : List ℕ → Valuation B} (site : RulePatternSite) :
    ∀ (path : List ℕ) (pattern : Pattern), noExplicitSubst pattern = true →
      (∀ name ∈ operations pattern, name ∈ names) →
      ∀ {xs : List A} {ys : List B}, List.Forall₂ bound xs ys →
      (∀ entry ∈ spineOccurrences (fun _ => 0) site path xs.length pattern, ∀ zs ws, zs.length = entry.depth →
        List.Forall₂ bound zs ws → relation (left entry.occurrence.path entry.occurrence.name zs)
          (right entry.occurrence.path entry.occurrence.name ws)) →
      relation (evalAt first left path xs pattern) (evalAt second right path ys pattern)
  | _, .bvar index, _, _, xs, ys, environments, _ => by
      simp only [evalAt]
      clear * - corresponds environments
      induction environments generalizing index with
      | nil => simpa using corresponds.junk
      | cons head _ ih =>
        cases index with
        | zero => simpa using corresponds.introduced head
        | succ index => simpa using ih index
  | path, .fvar name, _, _, xs, ys, environments, operands => by
      simp only [spineOccurrences, List.mem_singleton, forall_eq] at operands
      exact operands xs ys rfl environments
  | path, .apply label arguments, plain, inside, xs, ys, environments, operands => by
      simp only [operations, List.mem_cons] at inside
      simp only [noExplicitSubst] at plain
      simp only [spineOccurrences] at operands
      simp only [evalAt]
      exact corresponds.operation label (inside label (.inl rfl)) (corresponds.valuesAt site path 0 arguments plain
        (fun name mentioned => inside name (.inr mentioned)) environments operands)
  | path, .lambda name body, plain, inside, xs, ys, environments, operands => by
      simp only [spineOccurrences] at operands
      simp only [evalAt]
      exact corresponds.lam fun x y related =>
        corresponds.valueAt site (path ++ [0]) body plain inside (.cons related environments) operands
  | path, .multiLambda arity binders body, plain, inside, xs, ys, environments, operands => by
      simp only [spineOccurrences] at operands
      simp only [evalAt]
      refine corresponds.lamMulti fun values values' related =>
        corresponds.valueAt site (path ++ [0]) body plain inside (List.rel_append ?_ environments)
          (by rwa [show (List.ofFn values ++ xs).length = xs.length + arity by simp [Nat.add_comm]])
      rw [List.forall₂_iff_get]
      exact ⟨by simp, fun i _ _ => by simpa using related _⟩
  | _, .subst _ _, plain, _, _, _, _, _ => by simp [noExplicitSubst] at plain
  | path, .collection kind elements rest, plain, inside, xs, ys, environments, operands => by
      simp only [noExplicitSubst] at plain
      simp only [spineOccurrences, List.mem_append] at operands
      have each := corresponds.valuesAt site path 0 elements plain inside environments
        fun entry here => operands entry (.inl here)
      have start : relation (restValue first (left (path ++ [elements.length])) xs kind rest)
          (restValue second (right (path ++ [elements.length])) ys kind rest) := by
        cases rest with
        | none => exact corresponds.collectionUnit kind
        | some name =>
          simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, or_imp, forall_and,
            forall_eq] at operands
          exact operands.2 xs ys rfl environments
      simp only [evalAt]
      generalize evalListAt first left path 0 xs elements = firsts at each ⊢
      generalize evalListAt second right path 0 ys elements = seconds at each ⊢
      clear * - corresponds each start
      induction each with
      | nil => exact start
      | cons one _ previous => exact corresponds.collectionJoin kind one previous

/-- The ordered companion. -/
theorem valuesAt (corresponds : Corresponds relation bound first second names passed)
    {left : List ℕ → Valuation A} {right : List ℕ → Valuation B} (site : RulePatternSite) :
    ∀ (path : List ℕ) (index : ℕ) (patterns : List Pattern), allNoExplicitSubst patterns = true →
      (∀ name ∈ operationsList patterns, name ∈ names) →
      ∀ {xs : List A} {ys : List B}, List.Forall₂ bound xs ys →
      (∀ entry ∈ spineOccurrencesList (fun _ => 0) site path xs.length index patterns, ∀ zs ws,
        zs.length = entry.depth → List.Forall₂ bound zs ws →
        relation (left entry.occurrence.path entry.occurrence.name zs)
          (right entry.occurrence.path entry.occurrence.name ws)) →
      List.Forall₂ relation (evalListAt first left path index xs patterns) (evalListAt second right path index ys patterns)
  | _, _, [], _, _, _, _, _, _ => .nil
  | path, index, pattern :: patterns, plain, inside, xs, ys, environments, operands => by
      simp only [allNoExplicitSubst, Bool.and_eq_true] at plain
      simp only [operationsList, List.mem_append] at inside
      simp only [spineOccurrencesList, List.mem_append] at operands
      simp only [evalListAt]
      exact .cons
        (corresponds.valueAt site (path ++ [index]) pattern plain.1 (fun name mentioned => inside name (.inl mentioned))
          environments fun entry here => operands entry (.inl here))
        (corresponds.valuesAt site path (index + 1) patterns plain.2 (fun name mentioned => inside name (.inr mentioned))
          environments fun entry here => operands entry (.inr here))
end

/-- **Every expression over corresponding operations has corresponding values**, when its operands do. -/
theorem value (corresponds : Corresponds relation bound first second names passed) {left : Valuation A}
    {right : Valuation B} (operands : OperandsCorrespond relation bound left right) (pattern : Pattern)
    (plain : noExplicitSubst pattern = true) (inside : ∀ name ∈ operations pattern, name ∈ names)
    {xs : List A} {ys : List B} (environments : List.Forall₂ bound xs ys) :
    relation (eval first left xs pattern) (eval second right ys pattern) := by
  rw [← evalAt_const first left [] xs pattern, ← evalAt_const second right [] ys pattern]
  exact corresponds.valueAt .right [] pattern plain inside environments
    fun entry _ zs ws _ related => operands entry.occurrence.name zs ws related

/-- A clause over corresponding operations answers corresponding operands with corresponding values. -/
theorem answer (corresponds : Corresponds relation bound first second names passed) {clause : RewriteRule}
    (known : expressed names passed clause = true) {left : Valuation A} {right : Valuation B}
    (operands : OperandsCorrespond relation bound left right) :
    relation (ProofLanguage.answer first clause left) (ProofLanguage.answer second clause right) := by
  simp only [expressed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at known
  obtain ⟨⟨plain, inside⟩, applies⟩ := known
  refine corresponds.valueAt .right [] clause.right plain inside .nil fun entry here zs ws length related => ?_
  refine operands _ _ _ ?_
  rw [← evalList_eq_map, ← evalList_eq_map]
  exact corresponds.arguments _ _ related _ (length ▸ applies entry here)

/-- **The definition determines the checker.** Two hosts that satisfy a definition, and correspond on
the operations its clauses answer with, give corresponding answers to every question at corresponding
operands. Nothing is assumed about how either host computes its answers. -/
theorem answers {definition : LanguageDef.Source} (corresponds : Corresponds relation bound first second names passed)
    (firstSatisfies : Satisfies first definition) (secondSatisfies : Satisfies second definition)
    {clause : RewriteRule} (member : clause ∈ definition.rewrites) (known : expressed names passed clause = true)
    {left : Valuation A} {right : Valuation B} (operands : OperandsCorrespond relation bound left right) :
    relation (question first clause left) (question second clause right) := by
  rw [firstSatisfies clause member left, secondSatisfies clause member right]
  exact corresponds.answer known operands

/-- **Running the definition on a whole proof.** The clauses may ask their own questions about the parts
of a proof. Once a run has answered all of them, an expression over the operations remains, and a runtime
that performs these gets a value corresponding to the one that the question has in the host. The runtime
needs no meaning for the questions and proof formers, and nothing is assumed about its recursion. -/
theorem run {definition : LanguageDef.Source} (corresponds : Corresponds relation bound first second names passed)
    (satisfies : Satisfies first definition) (shape : definition.rewrites.all runs = true)
    (commutes : LeftCommutes first) {asked answered : Pattern}
    (ran : Relation.ReflTransGen (Rewrites definition) asked answered)
    (plain : noExplicitSubst answered = true) (performed : ∀ name ∈ operations answered, name ∈ names) :
    relation (Mettapedia.OSLF.Framework.FiniteModels.value first asked)
      (Mettapedia.OSLF.Framework.FiniteModels.value second answered) := by
  rw [value_of_run satisfies shape commutes ran]
  exact corresponds.value (fun _ _ _ _ => corresponds.junk) answered plain performed .nil

/-- **Every answer is represented.** Whatever a clause answers in the second host, it answers in the
first with a corresponding value, at operands that represent those of the second. For an operand under
binders this asks that what a binder introduces in the first host has one counterpart in the second. -/
theorem represented (corresponds : Corresponds relation bound first second names passed) {clause : RewriteRule}
    (known : expressed names passed clause = true) (binders : closed clause = true ∨ Relator.RightUnique bound)
    (represents : ∀ y, ∃ x, relation x y) (operands : Valuation B) :
    ∃ meant : Valuation A,
      relation (ProofLanguage.answer first clause meant) (ProofLanguage.answer second clause operands) ∧
      ∀ name env, ∃ env', relation (meant name env) (operands name env') := by
  classical
  rcases binders with isClosed | unique
  · refine ⟨fun name _ => (represents (operands name [])).choose, ?_,
      fun name _ => ⟨[], (represents (operands name [])).choose_spec⟩⟩
    have same : ProofLanguage.answer second clause operands =
        ProofLanguage.answer second clause fun name _ => operands name [] := by
      rw [answer_of_closed isClosed, answer_of_closed isClosed]
    rw [same]
    exact corresponds.answer known fun name _ _ _ => (represents (operands name [])).choose_spec
  · refine ⟨fun name env => if counterpart : ∃ env', List.Forall₂ bound env env' then
        (represents (operands name counterpart.choose)).choose
      else (represents (operands name [])).choose, ?_, fun name env => ?_⟩
    · refine corresponds.answer known fun name xs ys environments => ?_
      have counterpart : ∃ env', List.Forall₂ bound xs env' := ⟨ys, environments⟩
      have same : counterpart.choose = ys := unique.forall₂ counterpart.choose_spec environments
      simp only [dite_eq_left counterpart]
      exact Eq.subst (motive := fun env => relation _ (operands name env)) same
        (represents (operands name counterpart.choose)).choose_spec
    · by_cases counterpart : ∃ env', List.Forall₂ bound env env'
      · exact ⟨_, by simpa only [dite_eq_left counterpart] using
          (represents (operands name counterpart.choose)).choose_spec⟩
      · exact ⟨_, by simpa only [dite_eq_right counterpart] using (represents (operands name [])).choose_spec⟩

end Corresponds

/-- **Hosts with the same operations give the same answers.** -/
theorem answers_eq {first second : FiniteModel A} {definition : LanguageDef.Source} {names passed : List String}
    (junk : first.junk = second.junk) (lam : first.lam = second.lam)
    (lamMulti : first.lamMulti = second.lamMulti)
    (collectionUnit : first.collectionUnit = second.collectionUnit)
    (collectionJoin : first.collectionJoin = second.collectionJoin)
    (operation : ∀ name ∈ names ++ passed, first.operation name = second.operation name)
    (firstSatisfies : Satisfies first definition) (secondSatisfies : Satisfies second definition)
    {clause : RewriteRule} (member : clause ∈ definition.rewrites) (known : expressed names passed clause = true)
    (operands : Valuation A) :
    question first clause operands = question second clause operands := by
  have same_ : ∀ name ∈ names ++ passed, ∀ {xs ys : List A}, List.Forall₂ Eq xs ys →
      first.operation name xs = second.operation name ys := fun name inside xs ys same => by
    rw [List.forall₂_eq_eq_eq] at same
    rw [same, operation name inside]
  refine Corresponds.answers (relation := Eq) (bound := Eq) (names := names) (passed := passed) ?_ firstSatisfies
    secondSatisfies member known
    (fun name xs ys same => by rw [List.forall₂_eq_eq_eq] at same; rw [same])
  exact {
    junk := junk
    operation := fun name inside xs ys same => same_ name (List.mem_append_left _ inside) same
    introduced := id
    passing := fun name inside xs ys same => same_ name (List.mem_append_right _ inside) same
    lam := fun {f g} same => by
      rw [show f = g from funext fun x => same x x rfl, lam]
    lamMulti := fun {arity f g} same => by
      rw [show f = g from funext fun xs => same xs xs fun _ => rfl, lamMulti]
    collectionUnit := fun kind => by rw [collectionUnit]
    collectionJoin := fun kind _ _ _ _ one two => by rw [one, two, collectionJoin] }

/-! ## Checking the proofs of a logic -/

section Logic

variable (host : FiniteModel A) (definition : LanguageDef.Source)

/-- **The judgments a definition lets one obtain** from supplied ones: the answers to its questions at
operands that state only judgments already obtained. These are the theorems of an LCF kernel whose
inferences are the definition's proof formers. -/
inductive Obtained {J : Type u} (states : A → J → Prop) (supplied : J → Prop) : J → Prop
  | supplied {judgment : J} : supplied judgment → Obtained states supplied judgment
  | ask {judgment : J} {clause : RewriteRule} (operands : Valuation A) :
      clause ∈ definition.rewrites →
      (∀ name env premise, states (operands name env) premise → Obtained states supplied premise) →
      states (question host clause operands) judgment → Obtained states supplied judgment

/-- **The judgments a definition computes** when it is run on an implementation of its operations:
each question is answered by its clause. Questions and proof formers need no meaning of their own. -/
inductive Computed {J : Type u} (states : A → J → Prop) (supplied : J → Prop) : J → Prop
  | supplied {judgment : J} : supplied judgment → Computed states supplied judgment
  | run {judgment : J} {clause : RewriteRule} (operands : Valuation A) :
      clause ∈ definition.rewrites →
      (∀ name env premise, states (operands name env) premise → Computed states supplied premise) →
      states (answer host clause operands) judgment → Computed states supplied judgment

/-- **A definition checks the proofs of a logic**, from supplied judgments: these are
provable; each proof former answers with a provable judgment when its operands state provable ones;
and every rule of the logic is realized by the definition's questions. -/
structure Checks (logic : Signature.{u}) (states : A → logic.Judgment → Prop)
    (supplied : logic.Judgment → Prop) : Prop where
  satisfies : Satisfies host definition
  provable : ∀ judgment, supplied judgment → logic.Provable judgment
  sound : ∀ clause ∈ definition.rewrites, ∀ (operands : Valuation A) (judgment : logic.Judgment),
    (∀ name env premise, states (operands name env) premise → logic.Provable premise) →
    states (question host clause operands) judgment → logic.Provable judgment
  complete : ∀ (judgment : logic.Judgment) (rule : logic.Rule judgment),
    (∀ position, Obtained host definition states supplied (logic.hypothesis rule position)) →
    Obtained host definition states supplied judgment

variable {host definition}

/-- In a host that satisfies the definition, asking a question and running its clause obtain the same
judgments. -/
theorem computed_iff {J : Type u} {states : A → J → Prop} {supplied : J → Prop}
    (satisfies : Satisfies host definition) (judgment : J) :
    Computed host definition states supplied judgment ↔ Obtained host definition states supplied judgment := by
  constructor
  · intro computed
    induction computed with
    | supplied member => exact .supplied member
    | run operands member _ answered ih =>
      exact .ask operands member ih (by rwa [satisfies _ member operands])
  · intro obtained
    induction obtained with
    | supplied member => exact .supplied member
    | ask operands member _ answered ih =>
      exact .run operands member ih (by rwa [← satisfies _ member operands])

/-- What a definition computes on one implementation of its operations it computes on every
corresponding one whose values represent those of the first. -/
theorem Computed.transfer {J : Type u} {states : A → J → Prop} {supplied : J → Prop}
    {runtime : FiniteModel B} {relation bound : A → B → Prop} {names passed : List String}
    (corresponds : Corresponds relation bound host runtime names passed)
    (known : definition.rewrites.all (expressed names passed) = true)
    (binders : definition.rewrites.all closed = true ∨ Relator.RightUnique bound)
    (represents : ∀ y, ∃ x, relation x y) {reported : B → J → Prop}
    (agree : ∀ x y, relation x y → ∀ judgment, states x judgment ↔ reported y judgment) {judgment : J}
    (computed : Computed runtime definition reported supplied judgment) :
    Computed host definition states supplied judgment := by
  induction computed with
  | supplied member => exact .supplied member
  | @run judgment clause operands member _ answered ih =>
    obtain ⟨meant, related, origin⟩ := corresponds.represented (List.all_eq_true.mp known clause member)
      (binders.imp_left fun shape => List.all_eq_true.mp shape clause member) represents operands
    refine .run meant member (fun name env premise stated => ?_) ((agree _ _ related judgment).mpr answered)
    obtain ⟨env', here⟩ := origin name env
    exact ih name env' premise ((agree _ _ here premise).mp stated)

/-- **The judgments obtained are exactly the provable ones.** -/
theorem Checks.obtained_iff {logic : Signature.{u}} {states : A → logic.Judgment → Prop}
    {supplied : logic.Judgment → Prop} (checks : Checks host definition logic states supplied)
    (judgment : logic.Judgment) :
    Obtained host definition states supplied judgment ↔ logic.Provable judgment := by
  constructor
  · intro obtained
    induction obtained with
    | supplied member => exact checks.provable _ member
    | ask operands member _ answered ih => exact checks.sound _ member operands _ ih answered
  · exact Signature.Provable.induction logic checks.complete

/-- **For a logic given by rules, the definition's questions are the instances of the rules**: an
answer is a rule's conclusion from judgments that the operands state, and every instance of a rule is
supplied or answers a question whose operands state only its premises. -/
theorem checks_ofRules {J : Type u} {rules : List J → J → Prop} {states : A → J → Prop} {supplied : J → Prop}
    (satisfies : Satisfies host definition)
    (provable : ∀ judgment, supplied judgment → Mettapedia.Logic.Derives rules judgment)
    (sound : ∀ clause ∈ definition.rewrites, ∀ (operands : Valuation A) (judgment : J),
      states (question host clause operands) judgment → ∃ premises, rules premises judgment ∧
        ∀ premise ∈ premises, ∃ name env, states (operands name env) premise)
    (complete : ∀ premises judgment, rules premises judgment → supplied judgment ∨
      ∃ clause ∈ definition.rewrites, ∃ operands : Valuation A,
        states (question host clause operands) judgment ∧
        ∀ name env premise, states (operands name env) premise → premise ∈ premises) :
    Checks host definition (ofRules rules).signature states supplied where
  satisfies := satisfies
  provable judgment member := (derives_iff rules judgment).mp (provable judgment member)
  sound clause member operands judgment stated answered := by
    obtain ⟨premises, rule, origin⟩ := sound clause member operands judgment answered
    refine (derives_iff rules judgment).mp (.node premises judgment rule fun premise inside => ?_)
    obtain ⟨name, env, states⟩ := origin premise inside
    exact (derives_iff rules premise).mpr (stated name env premise states)
  complete judgment rule obtained := by
    obtain ⟨⟨⟨premises, _⟩, rule⟩, rfl⟩ := rule
    rcases complete premises _ rule with member | ⟨clause, member, operands, answered, stated⟩
    · exact .supplied member
    · refine .ask operands member (fun name env premise states => ?_) answered
      obtain ⟨position, here, rfl⟩ := List.getElem_of_mem (stated name env premise states)
      exact obtained ⟨position, here⟩

section Runtime

variable {logic : Signature.{u}} {states : A → logic.Judgment → Prop} {supplied : logic.Judgment → Prop}
  {program : FiniteModel B} {relation bound : A → B → Prop} {names passed : List String}
  {reported : B → logic.Judgment → Prop}

/-- **Running the definition is checking, once the operations are right.** A runtime that answers by
the clauses needs only an implementation of the operations that corresponds to those of the host: each
of its values represents some value and each value has a representation, and corresponding values
state the same judgments. Then it computes exactly the provable judgments. If operands stand under
binders, what a binder introduces has to correspond one to one. -/
theorem Checks.running (checks : Checks host definition logic states supplied)
    (corresponds : Corresponds relation bound host program names passed)
    (known : definition.rewrites.all (expressed names passed) = true)
    (binders : definition.rewrites.all closed = true ∨ Relator.BiUnique bound)
    (represents : ∀ y, ∃ x, relation x y) (represented : ∀ x, ∃ y, relation x y)
    (agree : ∀ x y, relation x y → ∀ judgment, states x judgment ↔ reported y judgment)
    (judgment : logic.Judgment) :
    Computed program definition reported supplied judgment ↔ logic.Provable judgment := by
  rw [← checks.obtained_iff judgment, ← computed_iff checks.satisfies judgment]
  exact ⟨Computed.transfer corresponds known (binders.imp_right (·.2)) represents agree,
    Computed.transfer corresponds.flip known
      (binders.imp_right fun unique _ _ _ one two => unique.1 one two) represented
      fun y x related judgment => (agree x y related judgment).symm⟩

/-- **Every runtime of a definition that checks a logic checks it too**, however it computes its
answers: it satisfies the definition, and its operations correspond to those of the given host. -/
theorem Checks.runtime (checks : Checks host definition logic states supplied)
    (corresponds : Corresponds relation bound host program names passed)
    (known : definition.rewrites.all (expressed names passed) = true)
    (binders : definition.rewrites.all closed = true ∨ Relator.BiUnique bound)
    (satisfies : Satisfies program definition)
    (represents : ∀ y, ∃ x, relation x y) (represented : ∀ x, ∃ y, relation x y)
    (agree : ∀ x y, relation x y → ∀ judgment, states x judgment ↔ reported y judgment) :
    Checks program definition logic reported supplied := by
  have exact_ : ∀ judgment, Obtained program definition reported supplied judgment ↔ logic.Provable judgment :=
    fun judgment => (computed_iff satisfies judgment).symm.trans
      (checks.running corresponds known binders represents represented agree judgment)
  exact {
    satisfies := satisfies
    provable := checks.provable
    sound := fun clause member operands judgment stated answered => (exact_ judgment).mp
      (.ask operands member (fun name env premise states => (exact_ premise).mpr (stated name env premise states))
        answered)
    complete := fun judgment rule premises => (exact_ judgment).mpr
      (Signature.Provable.rule logic rule fun position => (exact_ _).mp (premises position)) }

end Runtime

end Logic

/-! ## Controls -/

namespace Controls

/-- Proofs that a number is even: `Zero` proves it of zero, and `Step p` proves it of the number to
which its clause sends the number of `p`. -/
def evenness (step : Pattern) (more : List RewriteRule) : LanguageDef.Source :=
  .ofRows "Evenness" [] [] [] (
    [{ name := "Zero", typeContext := [], premises := [],
       left := .apply "prove" [.apply "Zero" []], right := .apply "Nought" [] },
     { name := "Step", typeContext := [("p", .base "Theorem")], premises := [],
       left := .apply "prove" [.apply "Step" [.fvar "p"]], right := step }] ++ more)

/-- Two more than an even number is even. -/
def even : LanguageDef.Source := evenness (.apply "AddTwo" [.fvar "p"]) []

/-- The clause for `Step` with another operation. -/
def mutated : LanguageDef.Source := evenness (.apply "Nought" []) []

/-- A further proof former, which claims that one is even. -/
def claiming : LanguageDef.Source := evenness (.apply "AddTwo" [.fvar "p"])
  [{ name := "Claim", typeContext := [], premises := [],
     left := .apply "prove" [.apply "Claim" []], right := .apply "One" [] }]

/-- The logic of even numbers. -/
inductive Rules : List ℕ → ℕ → Prop
  | zero : Rules [] 0
  | step (n : ℕ) : Rules [n] (n + 2)

theorem rules_even {n : ℕ} (derivation : Mettapedia.Logic.Derives Rules n) : Even n :=
  derivation.least Even fun _ _ rule premises => by
    cases rule with
    | zero => exact ⟨0, rfl⟩
    | step n => exact (premises n List.mem_cons_self).add ⟨1, rfl⟩

/-- Theorems as numbers; no number is a refusal. -/
def numbers : FiniteModel (Option ℕ) where
  junk := none
  lam _ := none
  operation
    | "prove", [n] => n
    | "Zero", [] | "Nought", [] => some 0
    | "Step", [n] | "AddTwo", [n] => n.map (· + 2)
    | "Claim", [] | "One", [] => some 1
    | _, _ => none

/-- Theorems as unary words, with the two operations of the definition and nothing for its questions
and proof formers. -/
def words : FiniteModel (Option (List Unit)) where
  junk := none
  lam _ := none
  operation
    | "Nought", [] => some []
    | "AddTwo", [word] => word.map (() :: () :: ·)
    | _, _ => none

/-- Unary words with a step of their own for each proof former. -/
def stepping : FiniteModel (Option (List Unit)) where
  junk := none
  lam _ := none
  operation
    | "prove", [word] => word
    | "Zero", [] => some []
    | "Step", [word] => word.map ([(), ()] ++ ·)
    | name, arguments => words.operation name arguments

theorem mem_even {clause : RewriteRule} : clause ∈ even.rewrites ↔
    clause = even.rewrites[0] ∨ clause = even.rewrites[1] := by
  simp [even, evenness, LanguageDef.Source.ofRows]

theorem closed_even {clause : RewriteRule} (member : clause ∈ even.rewrites) : closed clause = true :=
  List.all_eq_true.mp (by decide +kernel : even.rewrites.all closed = true) clause member

/-- **The definition checks the evenness of numbers.** -/
theorem even_checks :
    Checks numbers even (ofRules Rules).signature (fun value n => value = some n) fun _ => False := by
  refine checks_ofRules ?_ (fun _ none => none.elim) ?_ ?_
  · intro clause member operands
    rw [question_of_closed (closed_even member), answer_of_closed (closed_even member)]
    rcases mem_even.mp member with rfl | rfl <;>
      simp [even, evenness, LanguageDef.Source.ofRows, eval, evalList, numbers]
  · intro clause member operands n answered
    rw [question_of_closed (closed_even member)] at answered
    rcases mem_even.mp member with rfl | rfl
    · obtain rfl : 0 = n := Option.some.inj answered
      exact ⟨[], .zero, by simp⟩
    · obtain ⟨m, stated, rfl⟩ : ∃ m, operands "p" [] = some m ∧ m + 2 = n :=
        Option.map_eq_some_iff.mp answered
      exact ⟨[m], .step m, fun premise inside =>
        ⟨"p", [], stated.trans (congrArg some (List.mem_singleton.mp inside).symm)⟩⟩
  · intro premises n rule
    cases rule with
    | zero =>
      have member := mem_even.mpr (.inl rfl)
      exact .inr ⟨_, member, fun _ _ => none, by rw [question_of_closed (closed_even member)]; rfl, by simp⟩
    | step n =>
      have member := mem_even.mpr (.inr rfl)
      exact .inr ⟨_, member, fun _ _ => some n, by rw [question_of_closed (closed_even member)]; rfl,
        fun _ _ premise stated => List.mem_singleton.mpr (Option.some.inj stated).symm⟩

/-- A word represents its length, and only a refusal represents a refusal. -/
def Represents (number : Option ℕ) (word : Option (List Unit)) : Prop := number = word.map List.length

theorem words_correspond : Corresponds Represents Represents numbers words ["Nought", "AddTwo"] where
  junk := rfl
  operation name inside xs ys same := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    · cases same with
      | nil => rfl
      | cons _ rest => cases rest <;> rfl
    · cases same with
      | nil => rfl
      | cons one rest =>
        cases rest with
        | nil => simp only [Represents] at one; subst one; simp only [Represents, numbers, words, Option.map_map]; rfl
        | cons _ _ => rfl
  introduced := id
  lam _ := rfl
  lamMulti _ := rfl
  collectionUnit _ := rfl
  collectionJoin _ _ _ _ _ _ _ := rfl

theorem represented_number (number : Option ℕ) : ∃ word, Represents number word :=
  ⟨number.map (List.replicate · ()), by simp [Represents, Function.comp_def]⟩

/-- **Running the definition on words computes the even numbers**, by the two operations alone. -/
theorem words_compute (n : ℕ) :
    Computed words even (fun word n => word.map List.length = some n) (fun _ => False) n ↔
      Mettapedia.Logic.Derives Rules n :=
  (even_checks.running words_correspond (by decide) (.inl (by decide)) (fun word => ⟨_, rfl⟩)
    represented_number (fun _ _ same _ => same ▸ Iff.rfl) n).trans (derives_iff Rules n).symm

/-- The words alone are not a host of the definition: they give its questions no meaning. -/
theorem words_ask_nothing : ¬ Satisfies words even := by
  intro satisfies
  have member := mem_even.mpr (.inl rfl)
  have wrong := satisfies _ member fun _ _ => none
  rw [question_of_closed (closed_even member), answer_of_closed (closed_even member)] at wrong
  simp [even, evenness, LanguageDef.Source.ofRows, eval, evalList, words] at wrong

/-- With steps of their own they are, and check the same judgments. -/
theorem stepping_checks : Checks stepping even (ofRules Rules).signature
    (fun word n => word.map List.length = some n) fun _ => False :=
  even_checks.runtime (bound := Represents) (names := ["Nought", "AddTwo"]) (passed := [])
    { junk := rfl
      operation := fun name inside xs ys same => by
        have here := words_correspond.operation name inside same
        simp only [List.mem_cons, List.not_mem_nil, or_false] at inside
        rcases inside with rfl | rfl <;> exact here
      introduced := id
      lam := fun _ => rfl
      lamMulti := fun _ => rfl
      collectionUnit := fun _ => rfl
      collectionJoin := fun _ _ _ _ _ _ _ => rfl }
    (by decide) (.inl (by decide))
    (by
      intro clause member operands
      rw [question_of_closed (closed_even member), answer_of_closed (closed_even member)]
      rcases mem_even.mp member with rfl | rfl <;>
        simp [even, evenness, LanguageDef.Source.ofRows, eval, evalList, stepping, words])
    (fun word => ⟨_, rfl⟩) represented_number (fun _ _ same _ => same ▸ Iff.rfl)

/-! ### Running a whole proof -/

/-- The same proofs read as a whole: the clause for `Step` asks its own question about the smaller proof. -/
def recursive : LanguageDef.Source := evenness (.apply "AddTwo" [.apply "prove" [.fvar "p"]]) []

theorem recursive_satisfied : Satisfies numbers recursive := by
  intro clause member operands
  have shape : closed clause = true :=
    List.all_eq_true.mp (by decide +kernel : recursive.rewrites.all closed = true) clause member
  rw [question_of_closed shape, answer_of_closed shape]
  simp only [recursive, evenness, LanguageDef.Source.ofRows, List.append_nil, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl <;> simp [eval, evalList, numbers]

/-- The proof that four is even. -/
def four : Pattern := .apply "prove" [.apply "Step" [.apply "Step" [.apply "Zero" []]]]

/-- What the clauses leave of it: an expression over the two operations. -/
def ran : Pattern := .apply "AddTwo" [.apply "AddTwo" [.apply "Nought" []]]

/-- **The clauses run a whole proof**, the later steps inside the arguments of operations. -/
theorem four_ran : Relation.ReflTransGen (Rewrites recursive) four ran := by
  have zero : recursive.rewrites[0] ∈ recursive.rewrites := List.getElem_mem _
  have step : recursive.rewrites[1] ∈ recursive.rewrites := List.getElem_mem _
  have inside : ∀ {part part'}, Rewrites recursive part part' →
      Rewrites recursive (.apply "AddTwo" [part]) (.apply "AddTwo" [part']) := .argument "AddTwo" [] []
  refine .head (b := .apply "AddTwo" [.apply "prove" [.apply "Step" [.apply "Zero" []]]])
    (.here step rfl ⟨0, by decide +kernel⟩) ?_
  refine .head (b := .apply "AddTwo" [.apply "AddTwo" [.apply "prove" [.apply "Zero" []]]])
    (inside (.here step rfl ⟨0, by decide +kernel⟩)) ?_
  exact .single (inside (inside (.here zero rfl ⟨0, by decide +kernel⟩)))

/-- **A runtime needs only the operations**: words, which give the questions no meaning, get from the expression
that is left a word that represents the number proved even. -/
theorem four_represented : Represents (value numbers four) (value words ran) ∧ value numbers four = some 4 :=
  ⟨words_correspond.run recursive_satisfied (by decide +kernel) (fun _ _ _ _ _ => rfl) four_ran (by decide)
    (by decide), rfl⟩

/-- In a host that does not satisfy the definition a run changes the value: words have none for the question. -/
theorem run_changes_value : value words four ≠ value words ran := by decide

/-- **A clause with the wrong operation is refused**: the host of numbers does not satisfy it. -/
theorem mutated_refused : ¬ Satisfies numbers mutated := by
  intro satisfies
  have wrong := satisfies mutated.rewrites[1] (List.getElem_mem _) fun _ _ => some 0
  have shape : closed mutated.rewrites[1] = true := by decide +kernel
  rw [question_of_closed shape, answer_of_closed shape] at wrong
  simp [mutated, evenness, LanguageDef.Source.ofRows, eval, evalList, numbers] at wrong

/-- **Satisfying a definition is not enough to check a logic**: a proof former may claim what the logic
does not prove, and the host of numbers satisfies its clause all the same. -/
theorem claiming_unsound : Satisfies numbers claiming ∧
    ¬ Checks numbers claiming (ofRules Rules).signature (fun value n => value = some n) fun _ => False := by
  constructor
  · intro clause member operands
    have shape : closed clause = true :=
      List.all_eq_true.mp (by decide +kernel : claiming.rewrites.all closed = true) clause member
    rw [question_of_closed shape, answer_of_closed shape]
    simp only [claiming, evenness, LanguageDef.Source.ofRows, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> simp [eval, evalList, numbers]
  · intro checks
    have shape : closed claiming.rewrites[2] = true := by decide +kernel
    have claimed := (checks.obtained_iff (1 : ℕ)).mp (.ask (clause := claiming.rewrites[2]) (fun _ _ => none)
      (List.getElem_mem _) (by simp) (by rw [question_of_closed shape]; rfl))
    exact absurd (rules_even ((derives_iff Rules 1).mpr claimed)) (by decide)

end Controls

end Mettapedia.Logic.TierZero.Certification.ProofLanguage
