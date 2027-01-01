module

public import Mettapedia.Logic.TierZero.Certification.ProofLanguage
public import Mettapedia.Logic.TierZero.Certification.Systems.HOLLight
public import Mettapedia.Languages.OpenTheory.SourceBinding
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-!
# HOL Light's language of proofs, from its definition

The module `HOLProofs` defines HOL Light's ten primitive inferences: for each, one clause that reads
the inference as a sequent over operations on terms and contexts. This file connects that definition
to HOL Light's logic.

* **The verified inferences are a host of the definition** (`host_satisfies`): reading `derive` as
  the checked inference `InferenceRequest.check`, and the other operations as those on canonical
  terms, finite sets of hypotheses and axiom dependencies, all ten clauses hold.
* **The definition checks the proofs of HOL Light's logic** (`checks`): from the axioms that a
  policy admits, the theorems obtained by asking its questions are exactly those that HOL Light's
  rules derive (`obtained_iff`), hence derivable by the nine primitive rules of OpenTheory
  (`obtained_shared`).
* **Every runtime of the definition is a kernel for HOL Light**, in both ways a runtime can be right:
  by running the ten clauses over operations that respect a representation of these values
  (`running_iff`), or by steps of its own that satisfy the clauses (`runtime_checks`).

Two readings of terms meet in the definition. Theorems hold canonical terms, where renaming a bound
variable is invisible, while the premise of `BETA` compares the bound variable of a named term with
its argument. A value is therefore a term up to renaming or a term as written, and an operation on
canonical terms accepts either.

Controls: `Refl p` obtains `⊢ p = p`; abstraction over `p` is refused from `p = p ⊢ p = p`, where `p` is
free in a hypothesis; and the clause for abstraction without that condition is not satisfied by the
checked inferences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Framework.FiniteModels
open Mettapedia.Languages.HOLLight Mettapedia.Languages.OpenTheory
open Mettapedia.Languages.HOLLight.SourceSubstitution
open Mettapedia.Logic (Derives)
open ProofLanguage

section Source

open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

#module_file "../../../../../../../metta/gslt/module/HOLProofs.module"

end Source

namespace HOLProofs

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews in
/-- The definition, as the module states it. -/
def definition : LanguageDef.Source := module_language_view% HOLProofs.language.toOption

theorem definition_loaded : HOLProofs.language.toOption = some definition := by decide +kernel

/-! ## The host of checked inferences -/

/-- What a theorem rests on: its hypotheses up to renaming, and the axioms used. -/
structure Context where
  hyp : Finset CanonicalTerm
  axioms : Finset Sequent
  axiomsBoolean : ∀ tagged ∈ axioms, tagged.IsBool

namespace Context

def empty : Context := ⟨∅, ∅, by simp⟩

def of (input : Theorem) : Context := ⟨input.sequent.hyp, input.axioms, input.axiomsBoolean⟩

def union (first second : Context) : Context where
  hyp := first.hyp ∪ second.hyp
  axioms := first.axioms ∪ second.axioms
  axiomsBoolean tagged inside :=
    (Finset.mem_union.mp inside).elim (first.axiomsBoolean tagged) (second.axiomsBoolean tagged)

def remove (context : Context) (term : CanonicalTerm) : Context :=
  { context with hyp := context.hyp.erase term }

/-- Transform every hypothesis, when each has an image. -/
def image? (context : Context) (body : CanonicalTerm → Option CanonicalTerm) : Option Context :=
  if ∀ term ∈ context.hyp, (body term).isSome then
    some { context with hyp := context.hyp.biUnion fun term => (body term).toFinset }
  else none

/-- The theorem with this context and the given conclusion. -/
def conclude (context : Context) (conclusion : CanonicalTerm) : Theorem :=
  ⟨context.axioms, context.axiomsBoolean, ⟨context.hyp, conclusion⟩⟩

theorem image?_total (context : Context) (body : CanonicalTerm → CanonicalTerm) :
    context.image? (fun term => some (body term)) = some { context with hyp := context.hyp.image body } := by
  simp [image?, Finset.biUnion_singleton]

end Context

/-- The values of HOL Light's language of proofs. A result is a theorem or a refusal. -/
inductive Value where
  | undefined
  | term (term : CanonicalTerm)
  | written (term : CheckedSourceTerm)
  | context (context : Context)
  | test (holds : Bool)
  | typeMap (entries : List (Ty × Ty))
  | termMap (entries : List TermMaplet)
  | function (body : CanonicalTerm → Option CanonicalTerm)
  | inference (request : InferenceRequest)
  | result (outcome : Option Theorem)

namespace Value

def term? : Value → Option CanonicalTerm
  | term given => some given
  | written given => some given.canonical
  | _ => none

def written? : Value → Option CheckedSourceTerm
  | written given => some given
  | _ => none

/-- A variable, however it is given: it has one name in every alphabetic variant. -/
def name? (value : Value) : Option SourceVar :=
  value.term?.bind fun given => match given.term with
    | .free v => some v
    | _ => none

def context? : Value → Option Context
  | context given => some given
  | _ => none

def holds : Value → Bool
  | test given => given
  | _ => false

def typeMap? : Value → Option (List (Ty × Ty))
  | typeMap given => some given
  | _ => none

def termMap? : Value → Option (List TermMaplet)
  | termMap given => some given
  | _ => none

def function? : Value → Option (CanonicalTerm → Option CanonicalTerm)
  | function given => some given
  | _ => none

def inference? : Value → Option InferenceRequest
  | inference given => some given
  | _ => none

def theorem? : Value → Option Theorem
  | result outcome => outcome
  | _ => none

/-- An accepted result states its theorem, and nothing else states any. -/
def states (value : Value) (stated : Theorem) : Prop := value.theorem? = some stated

def sides? (value : Value) : Option (CanonicalTerm × CanonicalTerm) :=
  value.theorem?.bind fun input => input.sequent.concl.destEquality?

def ofTerm : Option CanonicalTerm → Value
  | some given => term given
  | none => undefined

def ofWritten : Option CheckedSourceTerm → Value
  | some given => written given
  | none => undefined

def ofContext : Option Context → Value
  | some given => context given
  | none => undefined

def ofInference : Option InferenceRequest → Value
  | some given => inference given
  | none => undefined

@[simp] theorem context?_context (given : Context) : (context given).context? = some given := rfl

@[simp] theorem holds_test (given : Bool) : (test given).holds = given := rfl

@[simp] theorem function?_function (given : CanonicalTerm → Option CanonicalTerm) :
    (function given).function? = some given := rfl

@[simp] theorem theorem?_result (outcome : Option Theorem) : (result outcome).theorem? = outcome := rfl

@[simp] theorem term?_term (given : CanonicalTerm) : (term given).term? = some given := rfl

@[simp] theorem term?_ofTerm (given : Option CanonicalTerm) : (ofTerm given).term? = given := by
  cases given <;> rfl

@[simp] theorem term?_ofWritten (given : Option CheckedSourceTerm) :
    (ofWritten given).term? = given.map CheckedSourceTerm.canonical := by
  cases given <;> rfl

@[simp] theorem written?_ofWritten (given : Option CheckedSourceTerm) :
    (ofWritten given).written? = given := by
  cases given <;> rfl

@[simp] theorem context?_ofContext (given : Option Context) : (ofContext given).context? = given := by
  cases given <;> rfl

@[simp] theorem inference?_ofInference (given : Option InferenceRequest) :
    (ofInference given).inference? = given := by
  cases given <;> rfl

end Value

/-- The immediate parts of a term as written; each is well typed because the whole is. -/
def checked? (source : SourceTerm) : Option CheckedSourceTerm :=
  match checked : source.inferType with
  | some ty => some ⟨source, ty, checked⟩
  | none => none

theorem checked?_eq {source : SourceTerm} {ty : Ty} (checked : source.inferType = some ty) :
    checked? source = some ⟨source, ty, checked⟩ := by
  unfold checked?
  split
  · rename_i ty' checked'
    obtain rfl : ty' = ty := Option.some.inj (checked'.symm.trans checked)
    rfl
  · rename_i refused
    rw [checked] at refused
    contradiction

section Operations

open Value

/-! The operations of the definition on these values, by the number of their arguments. Outside its
domain an operation is undefined, and a condition about undefined values fails. -/

def unary (name : String) (x : Value) : Value :=
  match name with
  | "Refl" => ofInference do return .refl (← x.term?)
  | "Beta" => ofInference do return .beta (← x.written?)
  | "Assume" => ofInference do return .assume (← x.term?)
  | "derive" => .result do (← x.inference?).check
  | "Hypotheses" => ofContext do return .of (← x.theorem?)
  | "Conclusion" => ofTerm do return (← x.theorem?).sequent.concl
  | "Left" => ofTerm do return (← x.sides?).1
  | "Right" => ofTerm do return (← x.sides?).2
  | "Singleton" => ofContext do return { Context.empty with hyp := {← x.term?} }
  | "Function" => ofWritten do
      match (← x.written?).source with
      | .app f _ => checked? f
      | _ => none
  | "Argument" => ofWritten do
      match (← x.written?).source with
      | .app _ a => checked? a
      | _ => none
  | "Binder" => ofWritten do
      match (← x.written?).source with
      | .abs v ty _ => return .ofVariable ⟨v, ty⟩
      | _ => none
  | "Body" => ofWritten do
      match (← x.written?).source with
      | .abs _ _ body => checked? body
      | _ => none
  | "Boolean" => .test (x.term?.any CanonicalTerm.isBoolB)
  | "Variable" => .test x.name?.isSome
  | "Equation" => .test x.sides?.isSome
  | "Typed" => .test (x.termMap?.bind admitTermSubstitution).isSome
  | _ => .undefined

def binary (name : String) (x y : Value) : Value :=
  match name with
  | "Trans" => ofInference do return .trans (← x.theorem?) (← y.theorem?)
  | "MkComb" => ofInference do return .mkComb (← x.theorem?) (← y.theorem?)
  | "Abs" => ofInference do return .abs (← x.name?) (← y.theorem?)
  | "EqMp" => ofInference do return .eqMp (← x.theorem?) (← y.theorem?)
  | "Deduct" => ofInference do return .deductAntisym (← x.theorem?) (← y.theorem?)
  | "Inst" => ofInference do return .inst (← x.termMap?) (← y.theorem?)
  | "InstType" => ofInference do return .instType (← x.typeMap?) (← y.theorem?)
  | "Sequent" => .result do return (← x.context?).conclude (← y.term?)
  | "Require" => .result (if x.holds then y.theorem? else none)
  | "Union" => ofContext do return (← x.context?).union (← y.context?)
  | "Remove" => ofContext do return (← y.context?).remove (← x.term?)
  | "Image" => ofContext do (← x.context?).image? (← y.function?)
  | "Equal" => ofTerm do (← x.term?).mkEquality? (← y.term?)
  | "App" => ofTerm do (← x.term?).apply? (← y.term?)
  | "Lambda" => ofTerm do return (← y.term?).abstractFree (← x.name?)
  | "Substitute" => ofTerm do return (← admitTermSubstitution (← x.termMap?)).apply (← y.term?)
  | "SubstituteType" => ofTerm do return (typeOnlySubstitution (← x.typeMap?)).apply (← y.term?)
  | "Alpha" => .test ((do return (← x.term?).same (← y.term?) : Option Bool).getD false)
  | "Identical" =>
      .test ((do return (← x.written?).source.same (← y.written?).source : Option Bool).getD false)
  | "Applicable" => .test (do (← x.term?).apply? (← y.term?) : Option CanonicalTerm).isSome
  | "Fresh" =>
      .test ((do return !hasFreeInHypothesesB (← x.name?) (← y.context?).hyp : Option Bool).getD false)
  | _ => .undefined

def operation (name : String) : List Value → Value
  | [] => if name = "NoHyps" then .context .empty else .undefined
  | [x] => unary name x
  | [x, y] => binary name x y
  | _ => .undefined

end Operations

/-- **The host of checked inferences**: `derive` is HOL Light's verified inference step. -/
def host : FiniteModel Value where
  junk := .undefined
  lam body := .function fun given => (body (.term given)).term?
  operation := operation

/-! ## Every clause holds -/

/-- `BETA` contracts to the body as written: the argument is the bound variable itself. -/
theorem betaReduce?_trivial (whole body : CheckedSourceTerm) {v : Name} {ty : Ty}
    (shape : whole.source = .app (.abs v ty body.source) (.var v ty)) :
    whole.canonical.betaReduce? = some body.canonical := by
  rw [CanonicalTerm.betaReduce?_eq_some_iff]
  refine ⟨ty, body.source.toDB [⟨v, ty⟩], (CheckedSourceTerm.ofVariable ⟨v, ty⟩).canonical, ?_, ?_⟩
  · simp [CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, shape, SourceTerm.toDB]
  · simp [CheckedSourceTerm.canonical, CheckedSourceTerm.ofVariable, SourceTerm.toDB, boundIndex,
      SourceTerm.instantiateAt_toDB_singleton]

section Clauses

open Value

/-- No clause applies an operand to anything. -/
theorem closed_clause {clause : RewriteRule} (member : clause ∈ definition.rewrites) : closed clause = true :=
  List.all_eq_true.mp (by decide +kernel : definition.rewrites.all closed = true) clause member

theorem host_satisfies : Satisfies host definition := by
  intro clause member operands
  rw [question_of_closed (closed_clause member), answer_of_closed (closed_clause member)]
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [eval, evalList, host, operation, unary, binary,
      ↓reduceIte, Option.pure_def, Option.bind_eq_bind, sides?, inference?_ofInference, term?_ofTerm,
      term?_ofWritten, written?_ofWritten, context?_ofContext, theorem?_result, holds_test,
      context?_context, function?_function, Value.result.injEq]
  -- Reflexivity
  · cases (operands "t" []).term? with
    | none => rfl
    | some t => simp only [InferenceRequest.check, checkRefl]; rfl
  -- Assumption
  · cases (operands "t" []).term? with
    | none => rfl
    | some t =>
      cases boolean : t.isBoolB <;>
        simp only [InferenceRequest.check, checkAssume, boolean, Option.any_some, Option.bind_some] <;> rfl
  -- Transitivity
  · cases (operands "p" []).theorem? with
    | none => rfl
    | some p =>
      cases (operands "q" []).theorem? with
      | none => simp
      | some q =>
        cases left : p.sequent.concl.destEquality? <;> cases right : q.sequent.concl.destEquality? <;>
          simp [InferenceRequest.check, checkTrans, left, right]
        rfl
  -- Combination
  · cases (operands "f" []).theorem? with
    | none => rfl
    | some f =>
      cases (operands "x" []).theorem? with
      | none => simp
      | some x =>
        cases left : f.sequent.concl.destEquality? <;> cases right : x.sequent.concl.destEquality? <;>
          simp [InferenceRequest.check, checkApp, left, right]
        rename_i first second
        cases first.1.apply? second.1 <;> cases first.2.apply? second.2 <;> simp
        rfl
  -- Abstraction
  · cases (operands "v" []).name? with
    | none => rfl
    | some v =>
      cases (operands "p" []).theorem? with
      | none => simp
      | some p =>
        cases sides : p.sequent.concl.destEquality? <;>
          simp [InferenceRequest.check, checkAbs, sides]
        change _ = if hasFreeInHypothesesB v p.sequent.hyp = false then _ else _
        cases hasFreeInHypothesesB v p.sequent.hyp <;> simp
        rfl
  -- Contraction
  · generalize operands "t" [] = value
    cases value with
    | written t =>
      obtain ⟨source, ty, checked⟩ := t
      simp only [written?, term?, Option.bind_some, InferenceRequest.check, checkSourceBeta]
      cases source with
      | app f a =>
        obtain ⟨fTy, fChecked, aTy, aChecked, -⟩ :
            ∃ fTy, f.inferType = some fTy ∧ ∃ aTy, a.inferType = some aTy ∧ True := by
          simp only [SourceTerm.inferType, Option.bind_eq_bind, Option.bind_eq_some_iff] at checked
          obtain ⟨fTy, fChecked, aTy, aChecked, -⟩ := checked
          exact ⟨fTy, fChecked, aTy, aChecked, trivial⟩
        simp only [checked?_eq fChecked, checked?_eq aChecked, Option.bind_some]
        cases f with
        | abs v dom body =>
          obtain ⟨bodyTy, bodyChecked⟩ : ∃ bodyTy, body.inferType = some bodyTy := by
            simp only [SourceTerm.inferType, Option.bind_eq_bind, Option.bind_eq_some_iff] at fChecked
            exact ⟨_, fChecked.choose_spec.1⟩
          simp only [checked?_eq bodyChecked, Option.bind_some, CheckedSourceTerm.ofVariable]
          cases a with
          | var w dom' =>
            by_cases same : v = w ∧ dom = dom'
            · obtain ⟨rfl, rfl⟩ := same
              simp [trivialBetaB, SourceTerm.same, checkBetaConv,
                betaReduce?_trivial ⟨_, ty, checked⟩ ⟨body, bodyTy, bodyChecked⟩ rfl]
              rfl
            · simp [trivialBetaB, SourceTerm.same, same]
          | _ => simp [trivialBetaB, SourceTerm.same]
        | _ => simp [trivialBetaB]
      | _ => simp [trivialBetaB]
    | _ => rfl
  -- Modus ponens
  · cases (operands "p" []).theorem? with
    | none => rfl
    | some p =>
      cases (operands "q" []).theorem? with
      | none => simp
      | some q =>
        cases sides : p.sequent.concl.destEquality? <;>
          simp [InferenceRequest.check, checkEqMp, sides]
        rfl
  -- Antisymmetry
  · cases (operands "p" []).theorem? with
    | none => rfl
    | some p =>
      cases (operands "q" []).theorem? with
      | none => simp
      | some q => simp [InferenceRequest.check, checkDeductAntisym]; rfl
  -- Instantiation
  · cases (operands "s" []).termMap? with
    | none => rfl
    | some entries =>
      cases (operands "p" []).theorem? with
      | none => simp
      | some p =>
        cases admitted : admitTermSubstitution entries with
        | none => simp [InferenceRequest.check, admitted]
        | some substitution =>
          simp [InferenceRequest.check, admitted, Context.image?_total, checkTheoremSubstitution]
          rfl
  -- Type instantiation
  · cases (operands "s" []).typeMap? with
    | none => simp
    | some entries =>
      cases (operands "p" []).theorem? with
      | none => simp
      | some p =>
        simp [InferenceRequest.check, Context.image?_total, checkTheoremSubstitution]
        rfl

/-- **What a question asks**: a checked inference, whose premises are stated by its operands. -/
theorem question_inference {clause : RewriteRule} (member : clause ∈ definition.rewrites)
    (operands : Valuation Value) :
    ∃ request : Option InferenceRequest,
      question host clause operands = .result (request.bind InferenceRequest.check) ∧
      ∀ inference ∈ request, ∀ premise ∈ inference.premises,
        ∃ name env, (operands name env).theorem? = some premise := by
  rw [question_of_closed (closed_clause member)]
  simp only [definition, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [eval, evalList, host, operation, unary, Option.pure_def,
      Option.bind_eq_bind, binary, inference?_ofInference]
    refine ⟨_, rfl, fun inference asked premise inside => ?_⟩
    simp only [Option.mem_def, Option.bind_eq_some_iff, Option.some.injEq] at asked
  case inl => obtain ⟨_, _, rfl⟩ := asked; simp [InferenceRequest.premises] at inside
  case inr.inl => obtain ⟨_, _, rfl⟩ := asked; simp [InferenceRequest.premises] at inside
  case inr.inr.inl =>
    obtain ⟨_, left, _, right, rfl⟩ := asked
    simp only [InferenceRequest.premises, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    exacts [⟨"p", [], left⟩, ⟨"q", [], right⟩]
  case inr.inr.inr.inl =>
    obtain ⟨_, left, _, right, rfl⟩ := asked
    simp only [InferenceRequest.premises, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    exacts [⟨"f", [], left⟩, ⟨"x", [], right⟩]
  case inr.inr.inr.inr.inl =>
    obtain ⟨_, _, _, stated, rfl⟩ := asked
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨"p", [], stated⟩
  case inr.inr.inr.inr.inr.inl =>
    obtain ⟨_, _, rfl⟩ := asked; simp [InferenceRequest.premises] at inside
  case inr.inr.inr.inr.inr.inr.inl =>
    obtain ⟨_, left, _, right, rfl⟩ := asked
    simp only [InferenceRequest.premises, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    exacts [⟨"p", [], left⟩, ⟨"q", [], right⟩]
  case inr.inr.inr.inr.inr.inr.inr.inl =>
    obtain ⟨_, left, _, right, rfl⟩ := asked
    simp only [InferenceRequest.premises, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl
    exacts [⟨"p", [], left⟩, ⟨"q", [], right⟩]
  all_goals
    obtain ⟨_, _, _, stated, rfl⟩ := asked
    obtain rfl := List.mem_singleton.mp inside
    exact ⟨"p", [], stated⟩

/-- Operands given by name. -/
def named (table : List (String × Value)) : Valuation Value := fun name _ =>
  (table.lookup name).getD .undefined

theorem named_states {table : List (String × Value)} {name : String} {env : List Value} {premise : Theorem}
    (states : (named table name env).theorem? = some premise) :
    ∃ entry ∈ table, entry.2.theorem? = some premise := by
  unfold named at states
  cases found : table.lookup name with
  | none => simp [found, theorem?] at states
  | some value =>
    rw [found] at states
    obtain ⟨before, after, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    exact ⟨(name, value), by simp, states⟩

/-- **Every inference is a question of the definition**, asked at its own premises. -/
theorem inference_question (inference : InferenceRequest) :
    ∃ clause ∈ definition.rewrites, ∃ operands : Valuation Value,
      question host clause operands = .result inference.check ∧
      ∀ name env premise, (operands name env).theorem? = some premise → premise ∈ inference.premises := by
  obtain ⟨position, inside, table, asked, stated⟩ : ∃ (position : ℕ) (inside : position < definition.rewrites.length)
      (table : List (String × Value)),
      question host definition.rewrites[position] (named table) = .result inference.check ∧
      ∀ entry ∈ table, ∀ premise, entry.2.theorem? = some premise → premise ∈ inference.premises := by
    cases inference with
    | refl t => exact ⟨0, by decide, [("t", .term t)], by rfl, by simp [theorem?]⟩
    | assume t => exact ⟨1, by decide, [("t", .term t)], by rfl, by simp [theorem?]⟩
    | trans p q =>
      exact ⟨2, by decide, [("p", .result (some p)), ("q", .result (some q))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | mkComb f x =>
      exact ⟨3, by decide, [("f", .result (some f)), ("x", .result (some x))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | abs v p =>
      exact ⟨4, by decide, [("v", .term ⟨.free v, v.ty, by simp⟩), ("p", .result (some p))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | beta t => exact ⟨5, by decide, [("t", .written t)], by rfl, by simp [theorem?]⟩
    | eqMp p q =>
      exact ⟨6, by decide, [("p", .result (some p)), ("q", .result (some q))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | deductAntisym p q =>
      exact ⟨7, by decide, [("p", .result (some p)), ("q", .result (some q))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | inst entries p =>
      exact ⟨8, by decide, [("s", .termMap entries), ("p", .result (some p))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
    | instType entries p =>
      exact ⟨9, by decide, [("s", .typeMap entries), ("p", .result (some p))], by rfl,
        by simp [theorem?, InferenceRequest.premises]⟩
  refine ⟨_, List.getElem_mem inside, named table, asked, fun name env premise states => ?_⟩
  obtain ⟨entry, member, states⟩ := named_states states
  exact stated entry member premise states

end Clauses

/-! ## The logic it checks -/

/-- A theorem that a policy admits as an axiom. -/
def Axiom (policy : AxiomPolicy) (out : Theorem) : Prop :=
  ∃ sequent : Sequent, sequent.hyp = ∅ ∧ policy sequent ∧ AxiomSemantics sequent out

/-- **The definition checks the proofs of HOL Light's logic**, from the axioms a policy admits. -/
theorem checks (policy : AxiomPolicy) :
    Checks host definition (HOLLight.signature policy) Value.states (Axiom policy) := by
  refine checks_ofRules host_satisfies (fun out ⟨sequent, empty, admitted, semantics⟩ => ?_) ?_ ?_
  · exact .node [] out (.inr ⟨sequent, rfl, empty, admitted, semantics⟩) (by simp)
  · intro clause member operands out answered
    obtain ⟨request, asked, origin⟩ := question_inference member operands
    rw [Value.states, asked, Value.theorem?_result, Option.bind_eq_some_iff] at answered
    obtain ⟨inference, here, checked⟩ := answered
    exact ⟨inference.premises,
      .inl ⟨inference, rfl, (InferenceRequest.check_eq_some_iff inference out).mp checked⟩,
      origin inference here⟩
  · rintro premises out (⟨inference, rfl, semantics⟩ | ⟨sequent, rfl, admitted⟩)
    · obtain ⟨clause, member, operands, asked, stated⟩ := inference_question inference
      refine .inr ⟨clause, member, operands, ?_, stated⟩
      rw [Value.states, asked, Value.theorem?_result]
      exact (InferenceRequest.check_eq_some_iff inference out).mpr semantics
    · exact .inl ⟨sequent, admitted⟩

/-- **The theorems obtained from the definition are HOL Light's theorems.** -/
theorem obtained_iff (policy : AxiomPolicy) (out : Theorem) :
    Obtained host definition Value.states (Axiom policy) out ↔ Derives (Rule policy) out :=
  ((checks policy).obtained_iff out).trans (HOLLight.provable_iff policy out)

/-- Each is derivable by the nine primitive rules of OpenTheory, with the same hypotheses and
axioms. -/
theorem obtained_shared (policy : AxiomPolicy) {out : Theorem}
    (obtained : Obtained host definition Value.states (Axiom policy) out) :
    Derives (PolicyPrimitiveRule policy) out :=
  derives_shared policy ((obtained_iff policy out).mp obtained)

/-- The operations with which the definition answers: what a runtime of HOL Light's proofs has to get
right. -/
def answering : List String :=
  ["Sequent", "Require", "Hypotheses", "Conclusion", "Left", "Right", "NoHyps", "Singleton", "Union",
    "Remove", "Image", "Equal", "App", "Lambda", "Function", "Argument", "Binder", "Body",
    "Substitute", "SubstituteType", "Boolean", "Variable", "Equation", "Alpha", "Identical",
    "Applicable", "Fresh", "Typed"]

section Runtime

variable {B : Type} {runtime : FiniteModel B} {relation bound : Value → B → Prop}
  {reported : B → Theorem → Prop}

/-- **Running the definition checks HOL Light's proofs, once its operations are right.** Suppose the
values of a runtime represent those of the host, theorems with their hypotheses and axioms and
refusals as refusals, and its operations respect the representation. Then the theorems it computes by
the ten clauses are exactly HOL Light's. -/
theorem running_iff (policy : AxiomPolicy) (corresponds : Corresponds relation bound host runtime answering)
    (represents : ∀ y, ∃ x, relation x y) (represented : ∀ x, ∃ y, relation x y)
    (agree : ∀ x y, relation x y → ∀ out, x.states out ↔ reported y out) (out : Theorem) :
    Computed runtime definition reported (Axiom policy) out ↔ (HOLLight.signature policy).Provable out :=
  (checks policy).running corresponds (by decide +kernel) (.inl (by decide +kernel)) represents represented
    agree out

/-- **So does every runtime with steps of its own that satisfies the ten clauses.** -/
theorem runtime_checks (policy : AxiomPolicy) (corresponds : Corresponds relation bound host runtime answering)
    (satisfies : Satisfies runtime definition) (represents : ∀ y, ∃ x, relation x y)
    (represented : ∀ x, ∃ y, relation x y)
    (agree : ∀ x y, relation x y → ∀ out, x.states out ↔ reported y out) :
    Checks runtime definition (HOLLight.signature policy) reported (Axiom policy) :=
  (checks policy).runtime corresponds (by decide +kernel) (.inl (by decide +kernel)) satisfies represents
    represented agree

end Runtime

namespace Controls

open ProofExecution.Controls (proposition equality reflexivityTheorem)

/-- Asking what `Refl p` establishes obtains `⊢ p = p`. -/
theorem reflexivity_obtained :
    Obtained host definition Value.states (Axiom emptyAxiomPolicy) reflexivityTheorem := by
  refine .ask (clause := definition.rewrites[0]) (fun _ _ => .term proposition) (List.getElem_mem _)
    (fun _ _ _ none => by simp [Value.states, Value.theorem?] at none) ?_
  have asked : question host definition.rewrites[0] (fun _ _ => .term proposition) =
      .result (InferenceRequest.refl proposition).check := rfl
  rw [asked]
  exact (checkRefl_eq_some_iff _ _).mpr
    ⟨equality, CanonicalTerm.equalityOfSameType_semantics _ _ rfl, rfl, rfl, rfl⟩

/-- `p = p ⊢ p = p`, in which `p` is free in a hypothesis. -/
def assumed : Theorem := Context.conclude ⟨{equality}, ∅, by simp⟩ equality

/-- The variable `p`, and `p = p ⊢ p = p`. -/
def operands : Valuation Value
  | "v", _ => .term proposition
  | _, _ => .result (some assumed)

/-- Abstraction over `p` is refused there. -/
theorem captured_refused : (question host definition.rewrites[4] operands).theorem? = none := by
  decide +kernel

/-- The clause for abstraction without its condition on the hypotheses. -/
def careless : RewriteRule where
  name := "Abstraction"
  typeContext := definition.rewrites[4].typeContext
  premises := []
  left := definition.rewrites[4].left
  right := .apply "Require" [.apply "Variable" [.fvar "v"], .apply "Require" [.apply "Equation" [.fvar "p"],
    .apply "Sequent" [.apply "Hypotheses" [.fvar "p"],
      .apply "Equal" [.apply "Lambda" [.fvar "v", .apply "Left" [.fvar "p"]],
        .apply "Lambda" [.fvar "v", .apply "Right" [.fvar "p"]]]]]]

/-- **The condition cannot be left out**: the checked inferences do not satisfy the careless clause,
which would answer with `p = p ⊢ (λp. p) = (λp. p)`. -/
theorem careless_refused : ¬ Satisfies host { definition with rewrites := [careless] } := by
  intro satisfies
  have wrong := congrArg (fun value => value.theorem?.isSome)
    (satisfies careless List.mem_cons_self operands)
  exact absurd wrong (by decide +kernel)

end Controls

end HOLProofs

end Mettapedia.Logic.TierZero.Certification.Systems
