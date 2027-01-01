module

public import Mettapedia.GSLT.Compilation.Hosting.Premises.ContextualInference
public import Mettapedia.GSLT.Compilation.ContextualRewriting
public import Mettapedia.OSLF.Syntax.ContextualFamilyAmbient

/-!
# Authored scoped steps as inference rules

An inference publishes a judgment with two endpoints. A child premise
reads the same judgment at its own declared object context. The source
and target at each port share one assignment of the rule's contextual
unknowns. The conclusion's proof is the firing with its ordered read
occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ScopedStepInference

open Mettapedia.OSLF.Binding (Signature Ctx Term MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source ScopedStepPremise TypeExpr)
open Mettapedia.OSLF.MeTTaIL.RuleBinding (siteBinders?_scopedStep)
open Mettapedia.GSLT.LanguageDef.BindingSyntax
open ScopedElaboration (metaArities)
open ScopedElaboration.SchemaElaboration
open EvaluationScopedSchemaTerms (toFamily toListArgs)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Interface.Frames (Frame)

def stepArity {S : Signature} (sort : S.Srt) : List (Ctx S × S.Srt) :=
  [([], sort), ([], sort)]

abbrev Claims (S : Signature) := Judgment (stepArity (S := S))

def claim {S : Signature} {F : Frame S} {Γ : Ctx S} {sort : S.Srt}
    (source target : Term (signature S F.arity) Γ sort) : Claims S F :=
  ⟨sort, Γ, .cons source (.cons target .nil)⟩

@[simp] theorem instantiate_claim {S : Signature} {F G : Frame S}
    {Γ : Ctx S} {sort : S.Srt} (σ : Assignment F.arity G.arity)
    (source target : Term (signature S F.arity) Γ sort) :
    (claim source target).instantiate σ = claim (instantiate σ source) (instantiate σ target) := rfl

abbrev Inference (S : Signature) :=
  Hosting.Premises.ContextualInference (stepArity (S := S))

abbrev ambientFrame {S : Signature} (ambient : Ctx S) (metas : List (MetaArity S)) : Frame S :=
  ⟨Fin (ambientMetas ambient metas).length, (ambientMetas ambient metas).get⟩

/-- All arguments of a judgment inherit its ambient context and retain
their declared binders. -/
def extendAmbientJudgment {S : Signature} {Head : Type} {arity : Head → List (Ctx S × S.Srt)}
    (ambient : Ctx S) {metas : List (MetaArity S)}
    (judgment : Judgment arity (⟨Fin metas.length, metas.get⟩ : Frame S)) :
    Judgment arity (ambientFrame ambient metas) :=
  ⟨judgment.head, judgment.context ++ ambient, extendAmbientArgs ambient (toListArgs judgment.arguments)⟩

section Authored

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}

abbrev ruleFrame (left : AuthoredSchema language n .left ty) : Frame (signatureOf language) :=
  ⟨Fin (metaArities (language.rewrites.get n) left.spec).length,
    (metaArities (language.rewrites.get n) left.spec).get⟩

structure Premise (language : LanguageDef.Source) (n : Fin language.rewrites.length)
    (i : Fin (language.rewrites.get n).premises.length) where
  step : ScopedStepPremise
  found : (language.rewrites.get n).premises[i.val]? = some (.scopedStep step)
  source : AuthoredOutputSchema language n (.premise i.val 0 0) step.resultType
  target : AuthoredOutputSchema language n (.premise i.val 0 1) step.resultType

def Premise.read (language : LanguageDef.Source) (n : Fin language.rewrites.length)
    (i : Fin (language.rewrites.get n).premises.length) : Option (Premise language n i) := do
  match found : (language.rewrites.get n).premises[i.val]? with
  | some (.scopedStep step) =>
    let source ← elaborateAuthoredOutput? language n (.premise i.val 0 0) step.resultType
    let target ← elaborateAuthoredOutput? language n (.premise i.val 0 1) step.resultType
    return ⟨step, found, source, target⟩
  | _ => none

def premiseOperand (left : AuthoredSchema language n .left ty)
    {i : Nat} {step : ScopedStepPremise}
    (found : (language.rewrites.get n).premises[i]? = some (.scopedStep step))
    {endpoint : Nat} (valid : endpoint < 2)
    (operand : AuthoredOutputSchema language n (.premise i 0 endpoint) step.resultType) :
    Term (signature (signatureOf language) (ruleFrame left).arity) step.binders step.resultType := by
  have same := Option.some.inj (operand.attached.symm.trans left.attached)
  have localContext := operand.atBinders
  rw [siteBinders?_scopedStep _ i step found endpoint valid] at localContext
  have term := operand.compiled.term
  rw [same, (Option.some.inj localContext).symm] at term
  exact toFamily term

def Premise.toClaim (left : AuthoredSchema language n .left ty)
    {i : Fin (language.rewrites.get n).premises.length} (premise : Premise language n i) :
    Claims (signatureOf language) (ruleFrame left) :=
  claim (F := ruleFrame left) (premiseOperand left premise.found (by decide) premise.source)
    (premiseOperand left premise.found (by decide) premise.target)

@[simp] theorem Premise.claim_context (left : AuthoredSchema language n .left ty)
    {i : Fin (language.rewrites.get n).premises.length} (premise : Premise language n i) :
    (premise.toClaim left).context = premise.step.binders := rfl

structure Authored (language : LanguageDef.Source) (n : Fin language.rewrites.length) (ty : TypeExpr) where
  left : AuthoredSchema language n .left ty
  right : AuthoredOutputSchema language n .right ty
  premises : (i : Fin (language.rewrites.get n).premises.length) → Premise language n i

def Authored.read (language : LanguageDef.Source) (n : Fin language.rewrites.length)
    (ty : TypeExpr) : Option (Authored language n ty) := do
  let left ← elaborateAuthoredSchema? language n .left ty
  let right ← elaborateAuthoredOutput? language n .right ty
  if found : ∀ i, (Premise.read language n i).isSome then
    some ⟨left, right, fun i => (Premise.read language n i).get (found i)⟩
  else none

def Authored.conclusion (source : Authored language n ty) :
    Claims (signatureOf language) (ruleFrame source.left) :=
  claim (F := ruleFrame source.left) (toFamily source.left.compiled.term)
    (toFamily (EvaluationAuthoredScopedRule.outputTerm source.left source.right))

abbrev Authored.inference (source : Authored language n ty) : Inference (signatureOf language) :=
  ⟨ruleFrame source.left, List.ofFn (fun i => (source.premises i).toClaim source.left), source.conclusion⟩

abbrev Authored.compile (source : Authored language n ty) :
    RuleSyntax.Rule (Claims (signatureOf language)) := source.inference.compile

/-- Interpret the authored inference at a caller context, preserving
its premise positions and extending both endpoints of every judgment. -/
def Authored.inferenceAt (source : Authored language n ty) (ambient : Ctx (signatureOf language)) :
    Inference (signatureOf language) := by
  let metas := metaArities (language := language) (language.rewrites.get n) source.left.spec
  exact {
    frame := ambientFrame ambient metas
    premises := source.inference.premises.map (extendAmbientJudgment ambient (metas := metas))
    conclusion := extendAmbientJudgment ambient (metas := metas) source.conclusion
  }

@[simp] theorem Authored.inferenceAt_conclusion_context (source : Authored language n ty)
    (ambient : Ctx (signatureOf language)) :
    (source.inferenceAt ambient).conclusion.context = ambient := rfl

theorem Authored.inferenceAt_premise_context (source : Authored language n ty)
    (ambient : Ctx (signatureOf language)) (i : Fin (language.rewrites.get n).premises.length) :
    ((source.inferenceAt ambient).premises[i.val]'(by simp [inferenceAt, inference])).context =
      (source.premises i).step.binders ++ ambient := by
  simp [inferenceAt, inference, extendAmbientJudgment]

theorem Authored.premise_context (source : Authored language n ty)
    (i : Fin (language.rewrites.get n).premises.length) :
    (source.compile.body.read[i.val]'(by simp [compile])).context =
      (source.premises i).step.binders := by
  simp [compile]

end Authored

section Firing

open RuleSyntax (Program Firing State)
open RuleSyntax.Contextual (declarations)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open Hosting.Premises (ContextualInference)
open Hosting.Premises.CallReturn.FiringClosure (Choice consequence)

abbrev stepFrames (S : Signature) := judgmentFrames (stepArity (S := S))

variable {language : LanguageDef.Source} {n : Fin language.rewrites.length} {ty : TypeExpr}
  {O : Type} [DecidableEq O] {Request Value : Type}

variable {P : Program.{1, 0, 0} (Claims (signatureOf language))}

abbrev Authored.firing (source : Authored language n ty) (atSite : P.Occurrences source.compile)
    {F : Frame (signatureOf language)} (read : List O) (made : O) :
    Firing O (declarations (signatureOf language)) P F := source.inference.firing atSite read made

variable {source : Authored language n ty} {B : Frame (signatureOf language)}
  {world : Request → State (Claims (signatureOf language)) O} {question : Request}

def Authored.choice (atSite : P.Occurrences source.compile) (read : List O) (made : O)
    (store : Assignment (world question).frame.arity B.arity)
    (instance_ : Assignment (ruleFrame source.left).arity B.arity)
    (premises : List (Request × Value)) (result : Value) :
    Choice (E := declarations (signatureOf language)) (P := P) (Value := Value) world (b := B) question :=
  ContextualInference.choice (source := source.inference) atSite read made store instance_ premises result

/-- In the call closure, a selected authored inference is exactly a
joint instance of its written conclusion and its ordered premises.
The store is interpreted by the same assignment at every premise port. -/
theorem Authored.choice_iff (atSite : P.Occurrences source.compile) (read : List O) (made : O)
    (store : Assignment (world question).frame.arity B.arity)
    (instance_ : Assignment (ruleFrame source.left).arity B.arity)
    (premises : List (Request × Value)) (result : Value)
    (label : Request → Value → Claims (signatureOf language) B) :
    (Authored.choice atSite read made store instance_ premises result).realizes (stepFrames (signatureOf language)) label ↔
      Enabled (fun _ : O => ()) (world question).present ((⟨[], read, [made]⟩ : Selection O).commit (T := Unit)) ∧
      (stepFrames (signatureOf language)).Models store (world question).knowledge ∧
      List.Forall₂ (fun wanted place => wanted.instantiate instance_ =
        ((world question).label place).instantiate store) source.compile.body.read read ∧
      source.conclusion.instantiate instance_ = label question result ∧
      List.Forall₂ (fun cite place => ((world question).label place).instantiate store = label cite.1 cite.2)
        premises read :=
  ContextualInference.choice_iff (source := source.inference) atSite read made store instance_ premises result label

/-- Each observed answer has the object context of a conclusion the
program can make. Contextual assignment preserves that context. -/
theorem firing_closure_context {S : Signature} {B : Frame S}
    {P : Program.{1, 0, 0} (Claims S)}
    {world : Request → State (Claims S) O} {label : Request → Value → Claims S B}
    {q : Request} {v : Value}
    (held : (consequence (E := declarations S) (P := P) (stepFrames S) world label).lfp q v) :
    ∃ site, ∃ term ∈ (P.rule site).body.produce, term.context = (label q v).context := by
  obtain ⟨site, term, member, _, context⟩ :=
    ContextualInference.firing_closure_head_context held
  exact ⟨site, term, member, context⟩

abbrev PremiseIndex (language : LanguageDef.Source) (n : Fin language.rewrites.length) :=
  Fin (language.rewrites.get n).premises.length

/-- At one rule occurrence, the available slots are its ordered premise schemata.
The result occurrence is fresh. A slot keeps the context of its authored premise. -/
def Authored.premiseState (source : Authored language n ty) :
    State (Claims (signatureOf language)) (Option (PremiseIndex language n)) where
  frame := ruleFrame source.left
  knowledge := []
  present := (List.ofFn (fun i : PremiseIndex language n => some i)).toFinset
  label
    | some i => (source.premises i).toClaim source.left
    | none => source.conclusion

private theorem forall₂_ofFn_iff {α β : Type} {R : α → β → Prop}
    {k : Nat} {left : Fin k → α} {right : Fin k → β} :
    List.Forall₂ R (List.ofFn left) (List.ofFn right) ↔ ∀ i, R (left i) (right i) := by
  rw [List.forall₂_iff_get]
  constructor
  · intro h i
    simpa using h.2 i (by simp) (by simp)
  · intro h
    refine ⟨by simp, ?_⟩
    intro i hi _
    simpa using h ⟨i, by simpa using hi⟩

private theorem premiseSelection_enabled (source : Authored language n ty) :
    Enabled (fun _ : Option (PremiseIndex language n) => ()) source.premiseState.present
      ((⟨[], List.ofFn some, [none]⟩ : Selection (Option (PremiseIndex language n))).commit (T := Unit)) := by
  constructor <;> simp [Authored.premiseState, Selection.commit]
  exact Finset.Subset.rfl

/-- At the authored premise occurrences, a firing matches exactly a joint
instance of the conclusion and the premises in their written order. -/
theorem Authored.premiseChoice_iff (source : Authored language n ty)
    (atSite : P.Occurrences source.compile)
    (instance_ : Assignment (ruleFrame source.left).arity B.arity)
    (question : Request) (result : Value)
    (cite : PremiseIndex language n → Request × Value)
    (label : Request → Value → Claims (signatureOf language) B) :
    (Authored.choice (world := fun _ : Request => source.premiseState)
      (question := question) atSite (List.ofFn some) none instance_ instance_ (List.ofFn cite)
      result).realizes (stepFrames (signatureOf language)) label ↔
      source.conclusion.instantiate instance_ = label question result ∧
        ∀ i, ((source.premises i).toClaim source.left).instantiate instance_ =
          label (cite i).1 (cite i).2 := by
  refine (Authored.choice_iff (world := fun _ : Request => source.premiseState)
    (question := question) atSite (List.ofFn some) none instance_ instance_ (List.ofFn cite) result
    label).trans ?_
  constructor
  · rintro ⟨_, _, _, conclusion, premises⟩
    have each := forall₂_ofFn_iff.mp premises
    exact ⟨conclusion, each⟩
  · rintro ⟨conclusion, premises⟩
    refine ⟨premiseSelection_enabled source, ?_, ?_, conclusion, ?_⟩
    · intro equation member
      cases member
    · exact forall₂_ofFn_iff.mpr (fun _ => rfl)
    · exact forall₂_ofFn_iff.mpr premises

end Firing

#print axioms Authored.premise_context
#print axioms Authored.choice_iff

end Mettapedia.GSLT.Compilation.ScopedStepInference
