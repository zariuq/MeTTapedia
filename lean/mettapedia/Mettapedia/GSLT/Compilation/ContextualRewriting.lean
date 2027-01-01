module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Contextual
public import Mettapedia.GSLT.Compilation.EvaluationAuthoredScopedRule
public import Mettapedia.GSLT.Compilation.EvaluationScopedSchemaObjectAssignment
public import Mettapedia.GSLT.Compilation.Hosting.Premises.FiringClosure
public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration

/-!
# A rewrite at a selected contextual term

An authored contraction carries both sides and its premise patterns in
a declaration frame. One firing takes the selected term, reads the
ordered premise occurrences, and makes the instantiated result. A model
consists of compatible assignments to the store and rule frames.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ContextualRewriting

open Mettapedia.OSLF.Binding (Signature MetaArity withMetas UnpositionedRewrite)
open Mettapedia.OSLF.Binding.ContextualFamily
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits (Enabled)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open Interface.Frames (Frame)
open RuleSyntax
open RuleSyntax.Contextual (Terms declarations canonical canonicalOpening copair weakenNames
  copair_opening copair_weaken canonical_fresh)

variable {S : Signature} {F N B : Frame S} {O : Type} [DecidableEq O]

/-- Both sides of a rewrite share the same contextual unknowns. -/
structure Rewrite (S : Signature) where
  frame : Frame S
  left : Terms S frame
  right : Terms S frame
  premises : List (Terms S frame) := []

def Rewrite.compile (source : Rewrite S) : Rule (Terms S) :=
  ⟨source.frame, ⟨[source.left], source.premises, [], [], [source.right]⟩, []⟩

def compile (source : List (Rewrite S)) : Program.{1, 0, 0} (Terms S) where
  Site := Fin source.length
  rule index := (source.get index).compile

def site (source : List (Rewrite S)) (index : Fin source.length) : (compile source).Site :=
  index

theorem rule_at_site (source : List (Rewrite S)) (index : Fin source.length) :
    (compile source).rule (site source index) = (source.get index).compile := rfl

open EvaluationScopedSchemaTerms (toFamily Bodies objectAssignment instantiate_objects object)

def ofBindingRule {arities : List (MetaArity S)}
    (rule : UnpositionedRewrite (withMetas S arities)) : Rewrite S where
  frame := ⟨Fin arities.length, arities.get⟩
  left := observe (toFamily rule.lhs)
  right := observe (toFamily rule.rhs)

theorem binding_rule_instance {arities : List (MetaArity S)}
    (rule : UnpositionedRewrite (withMetas S arities)) (bodies : Bodies S arities) :
    instantiateObservation (objectAssignment bodies) (ofBindingRule rule).left =
        observe (object (Mettapedia.OSLF.Binding.instantiate bodies rule.lhs)) ∧
      instantiateObservation (objectAssignment bodies) (ofBindingRule rule).right =
        observe (object (Mettapedia.OSLF.Binding.instantiate bodies rule.rhs)) :=
  ⟨congrArg observe (instantiate_objects bodies rule.lhs),
    congrArg observe (instantiate_objects bodies rule.rhs)⟩

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source TypeExpr)
open LanguageDef.BindingSyntax (signatureOf)
open LanguageDef.BindingSyntax.ScopedElaboration (metaArities)
open LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration (AuthoredSchema AuthoredOutputSchema)

/-- Both sides of an authored conclusion use the declaration at its
original rule occurrence. The output uses its elaborated substitution. -/
def authoredRule {language : LanguageDef.Source} {index : Fin language.rewrites.length} {sort : TypeExpr}
    (left : AuthoredSchema language index .left sort)
    (right : AuthoredOutputSchema language index .right sort) :
    UnpositionedRewrite (withMetas (signatureOf language) (metaArities (language.rewrites.get index) left.spec)) where
  ctx := []
  sort := sort
  lhs := left.compiled.term
  rhs := EvaluationAuthoredScopedRule.outputTerm left right

def ofAuthoredConclusion {language : LanguageDef.Source} {index : Fin language.rewrites.length} {sort : TypeExpr}
    (left : AuthoredSchema language index .left sort)
    (right : AuthoredOutputSchema language index .right sort) : Rewrite (signatureOf language) :=
  ofBindingRule (authoredRule left right)

def selection (taken made : O) (premises : List O) : Selection O := ⟨[taken], premises, [made]⟩

variable {program : Program (Terms S)} {source : Rewrite S}

def firing (occurrence : program.Occurrences source.compile)
    (taken made : O) (premises : List O) : Firing O (declarations S) program F :=
  canonical source.compile occurrence (selection taken made premises) []

def Matches (source : Rewrite S) (state : State (Terms S) O)
    (taken : O) (premises : List O)
    (store : Assignment state.frame.arity B.arity)
    (subst : Assignment source.frame.arity B.arity) : Prop :=
  (Frames.contextual S).Models store state.knowledge ∧
    instantiateObservation subst source.left = instantiateObservation store (state.label taken) ∧
    ∀ pair ∈ source.premises.zip premises,
      instantiateObservation subst pair.1 = instantiateObservation store (state.label pair.2)

omit [DecidableEq O] in
theorem models_iff (state : State (Terms S) O)
    (occurrence : program.Occurrences source.compile) (taken made : O) (premises : List O)
    (store : Assignment state.frame.arity B.arity)
    (subst : Assignment source.frame.arity B.arity) :
    (Frames.contextual S).Models (copair S store subst)
        ((firing occurrence taken made premises).information (Frames.contextual S) state) ↔
      Matches source state taken premises store subst := by
  let extended := Contextual.extend S state.frame source.frame
  let known : EquationStore (Terms S extended) :=
    (Frames.contextual S).applyStore (weakenNames S state.frame source.frame) state.knowledge
  let equations : EquationStore (Terms S extended) :=
    [(instantiateObservation (canonicalOpening S state.frame source.frame) source.left,
      instantiateObservation (weakenNames S state.frame source.frame) (state.label taken))]
  let observed : EquationStore (Terms S extended) := (source.premises.zip premises).map fun (term, place) =>
    (instantiateObservation (canonicalOpening S state.frame source.frame) term,
      instantiateObservation (weakenNames S state.frame source.frame) (state.label place))
  let selected : EquationStore (Terms S extended) :=
    (source.premises.map (instantiateObservation (canonicalOpening S state.frame source.frame))).zipWith
      (fun term place => (term, instantiateObservation (weakenNames S state.frame source.frame)
        (state.label place))) premises
  have opened : selected = observed := by
    simp only [selected, observed, List.zipWith_map_left, List.map_zip_eq_zipWith]
    rfl
  have information : (firing occurrence taken made premises).information (Frames.contextual S) state =
      known ++ (equations ++ observed) := by
    change List.append (List.append (List.append known equations) selected) [] =
      List.append known (List.append equations observed)
    exact (List.append_nil ((known.append equations).append selected)).trans
      ((List.append_assoc known equations selected).trans
        (congrArg (fun tail => known.append (equations.append tail)) opened))
  have same : Assignment.compose (copair S store subst) (weakenNames S state.frame source.frame) = store := by
    funext name
    exact instantiate_generator (copair S store subst) (.inl name)
  have retains : (Frames.contextual S).Models (copair S store subst) known ↔
      (Frames.contextual S).Models store state.knowledge := by
    exact (Frames.models_applyStore (X := Frames.contextual S) _ _ _).trans
      (Iff.of_eq (congrArg (fun assignment => (Frames.contextual S).Models assignment state.knowledge) same))
  have matched : (Frames.contextual S).Models (copair S store subst) equations ↔
      instantiateObservation subst source.left = instantiateObservation store (state.label taken) := by
    simp only [equations, Frames.Models, List.forall_mem_singleton, Frames.Solves, Frames.contextual]
    rw [copair_opening, copair_weaken]
  have read : (Frames.contextual S).Models (copair S store subst) observed ↔
      ∀ pair ∈ source.premises.zip premises,
        instantiateObservation subst pair.1 = instantiateObservation store (state.label pair.2) := by
    simp only [observed, Frames.Models, List.forall_mem_map]
    apply forall_congr'
    rintro ⟨term, place⟩
    apply imp_congr_right
    intro _
    change (instantiateObservation (copair S store subst)
        (instantiateObservation (canonicalOpening S state.frame source.frame) term) =
      instantiateObservation (copair S store subst)
        (instantiateObservation (weakenNames S state.frame source.frame) (state.label place))) ↔ _
    rw [copair_opening, copair_weaken]
  rw [information, Frames.models_append, Frames.models_append, retains, matched, read]
  exact Iff.rfl

omit [DecidableEq O] in
theorem shapes (state : State (Terms S) O)
    (occurrence : program.Occurrences source.compile) (taken made : O) (premises : List O)
    (aligned : source.premises.length = premises.length) :
    (firing occurrence taken made premises).Shapes (Frames.contextual S) state := by
  refine ⟨canonical_fresh state source.compile occurrence _ _, ?_⟩
  simp [firing, canonical, Rewrite.compile, selection, aligned]

theorem admitted_iff (state : State (Terms S) O)
    (occurrence : program.Occurrences source.compile) (taken made : O) (premises : List O) :
    (firing occurrence taken made premises).Admits (Frames.contextual S) state ↔
      source.premises.length = premises.length ∧
      Enabled (fun _ : O => ()) state.present
        ((selection taken made premises).commit (T := Unit)) ∧
      ∃ (target : Frame S) (store : Assignment state.frame.arity target.arity)
        (subst : Assignment source.frame.arity target.arity),
        Matches source state taken premises store subst := by
  constructor
  · intro admitted
    obtain ⟨target, assigns, model⟩ := admitted.2.2.1
    let store : Assignment state.frame.arity target.arity := fun name => assigns (.inl name)
    let subst : Assignment source.frame.arity target.arity := fun name => assigns (.inr name)
    have same : copair S store subst = assigns := by funext name; cases name <;> rfl
    exact ⟨admitted.1.2.2.2.2.1, admitted.2.1, target, store, subst,
      (models_iff state occurrence taken made premises store subst).mp (same.symm ▸ model)⟩
  · rintro ⟨aligned, enabled, target, store, subst, matched⟩
    refine ⟨shapes state occurrence taken made premises aligned, enabled,
      ⟨target, copair S store subst, (models_iff state occurrence taken made premises store subst).mpr matched⟩, ?_⟩
    intro _ _ _
    constructor <;> intro _ impossible <;> exact False.elim (List.not_mem_nil impossible)

theorem result_at (state : State (Terms S) O)
    (occurrence : program.Occurrences source.compile) (taken made : O) (premises : List O)
    (aligned : source.premises.length = premises.length)
    (store : Assignment state.frame.arity B.arity)
    (subst : Assignment source.frame.arity B.arity) :
    instantiateObservation (copair S store subst)
      (((firing occurrence taken made premises).result (Frames.contextual S) state).label made) =
        instantiateObservation subst source.right := by
  have madeLabel := Firing.result_label_made (f := firing occurrence taken made premises)
    (X := Frames.contextual S) (s := state) (shapes state occurrence taken made premises aligned)
    (o := made) (t := instantiateObservation (canonicalOpening S state.frame source.frame) source.right)
    (by exact List.mem_singleton_self _)
  exact (congrArg (instantiateObservation (copair S store subst)) madeLabel).trans
    (copair_opening S store subst source.right)

section Calls

open Hosting.Premises.CallReturn.FiringClosure (Choice)

variable {P : Program.{1, 0, 0} (Terms S)} {Request Value : Type}
variable {world : Request → State (Terms S) O} {question : Request}

def callChoice (occurrence : P.Occurrences source.compile)
    (taken made : O) (premises : List O)
    (store : Assignment (world question).frame.arity B.arity)
    (subst : Assignment source.frame.arity B.arity)
    (claims : List (Request × Value)) (answer : Value) :
    Choice (E := declarations S) (P := P) (Value := Value) world (b := B) question :=
  ⟨firing occurrence taken made premises, copair S store subst, made, answer, claims⟩

/-- In the contextual action, a call reading uses the same assignment
at the redex, all premise ports, and the published contractum. -/
theorem callChoice_iff (occurrence : P.Occurrences source.compile)
    (taken made : O) (premises : List O)
    (store : Assignment (world question).frame.arity B.arity)
    (subst : Assignment source.frame.arity B.arity)
    (claims : List (Request × Value)) (answer : Value) (label : Request → Value → Terms S B) :
    (callChoice occurrence taken made premises store subst claims answer).realizes (Frames.contextual S) label ↔
      source.premises.length = premises.length ∧
      Enabled (fun _ : O => ()) (world question).present ((selection taken made premises).commit (T := Unit)) ∧
      Matches source (world question) taken premises store subst ∧
      instantiateObservation subst source.right = label question answer ∧
      List.Forall₂ (fun claim place =>
        instantiateObservation store ((world question).label place) = label claim.1 claim.2) claims premises := by
  let state := world question
  let f := firing (F := state.frame) occurrence taken made premises
  let σ := copair S store subst
  have reads (claim : Request × Value) (place : O) :
      instantiateObservation σ (f.row (Frames.contextual S) state place) = label claim.1 claim.2 ↔
        instantiateObservation store (state.label place) = label claim.1 claim.2 := by
    change (instantiateObservation (copair S store subst)
      (instantiateObservation (weakenNames S state.frame source.frame) (state.label place)) =
      label claim.1 claim.2) ↔ _
    rw [copair_weaken]
  constructor
  · rintro ⟨step, model, _, published, cited⟩
    obtain ⟨aligned, enabled, _⟩ := (admitted_iff state occurrence taken made premises).mp step
    have matched := (models_iff state occurrence taken made premises store subst).mp model
    have result := result_at state occurrence taken made premises aligned store subst
    exact ⟨aligned, enabled, matched, result.symm.trans published,
      cited.imp fun claim place => (reads claim place).mp⟩
  · rintro ⟨aligned, enabled, matched, published, cited⟩
    have step := (admitted_iff state occurrence taken made premises).mpr
      ⟨aligned, enabled, B, store, subst, matched⟩
    have result := result_at state occurrence taken made premises aligned store subst
    refine ⟨step, (models_iff state occurrence taken made premises store subst).mpr matched,
      List.mem_singleton_self made, result.trans published, ?_⟩
    exact cited.imp fun claim place => (reads claim place).mpr

end Calls

#print axioms admitted_iff
#print axioms result_at
#print axioms callChoice_iff

end Mettapedia.GSLT.Compilation.ContextualRewriting
