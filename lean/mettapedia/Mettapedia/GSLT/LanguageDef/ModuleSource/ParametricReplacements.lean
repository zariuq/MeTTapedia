module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricImports
public import Mettapedia.GSLT.LanguageDef.ModuleSource.DeclarationActions
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport

/-!
# Named constructor replacement in a parametric scope

A replacement names one constructor in the current theory instance.
The ordinary declaration supplies its result and named argument
slots. Transport acts recursively on the hypotheses and conclusions
of every rule at that point. The surrounding sort telescopes, claims,
fresh names and contexts are retained.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements

open Parametric
open ParametricDecode (Rule Hypothesis Goal)
open ParametricDeclarations (Written)
open Mettapedia.OSLF.MeTTaIL Syntax
open SignatureInterpretation (ReplacementPlan buildReplacementPlan paramName checkPatternArity
  ArityWellFormed allApplies namedArguments? replacementSourceArities)
open InterpretationAgreement (specPattern planArgAction)
open LbnfDecode (Decode)

abbrev Scope := ParametricDeclarations.Block

variable {V S : Type}

/-- Ordinary spellings of fields from the actual supplying constructor.
Any parameters outside those fields stay in their lexical scope. -/
def parameter (field : Parametric.Field (SortExpr V)) : Option TermParam := do
  let body ← field.body.toTypeExpr?
  match field.binders with
  | [] => return .simple field.name body
  | [(x,a)] => return .abstractionNamed x field.name (.arrow (← a.toTypeExpr?) body)
  | _ => none

def profile (s : Written Constructor) : Option GrammarRule := do
  let .base category ← s.body.result.toTypeExpr? | none
  let params ← s.body.fields.mapM parameter
  return {label := s.body.label,category,params,syntaxPattern := s.body.syntaxPattern}

theorem profile_name {s : Written Constructor} {g : GrammarRule} (ok : profile s = some g) :
    g.label = s.body.label := by
  obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp ok
  cases t <;> try contradiction
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done; rfl

def field : TermParam → Option (Parametric.Field (SortExpr V))
  | .simple name t => some ⟨name,[],.ofTypeExpr t⟩
  | .abstractionNamed x name t => do
    let some (.arrow a b) := WellSorted.parameterType? (.abstractionNamed x name t) | none
    return ⟨name,[(x,.ofTypeExpr a)],.ofTypeExpr b⟩
  | .multiAbstractionNamed .. => none

def declaration (s : Written Constructor) (g : GrammarRule) : Option (Written Constructor) := do
  let fields ← g.params.mapM (field (V := Parameter s.names))
  return ⟨s.names,s.distinct,⟨g.label,fields,.con g.category [],g.syntaxPattern⟩⟩

theorem declaration_shape {s t : Written Constructor} {g : GrammarRule}
    (ok : declaration s g = some t) :
    t.names = s.names ∧ t.body.label = g.label ∧ t.body.fields.length = g.params.length ∧
      t.body.result = .con g.category [] ∧ t.body.syntaxPattern = g.syntaxPattern := by
  obtain ⟨fields,read,done⟩ := Option.bind_eq_some_iff.mp ok
  cases done
  exact ⟨rfl,rfl,(List.mapM_eq_some_iff_forall₂.mp read).length_eq.symm,rfl,rfl⟩

/-- All occurrences are counted in their original terms. A scoped
path still has a path claim after both endpoints move. -/
def terms : Hypothesis S → List Pattern
  | .call c => c.args
  | .fresh _ _ ps => ps.flatMap terms
  | .assuming h ps => h.args ++ ps.flatMap terms
  | .proving _ _ _ l r => [l,r]
  | .absent _ x => [x]
  | .each _ _ p => terms p

def results : Goal → List Pattern
  | .judgment c => c.args
  | .equation x y | .rewriting x y => [x,y]

def operands (r : Rule S) : List Pattern :=
  r.hypotheses.flatMap terms ++ results r.goal ++
    (r.bindings.toList.flatMap (·.occurrences) ++ r.remainders).flatMap (·.arguments)

variable {old new : GrammarRule} (plan : ReplacementPlan old new)

def move : Hypothesis S → Hypothesis S
  | .call c => .call ((Change.replaceTerm plan).call c)
  | .fresh x a ps => .fresh x a (ps.map move)
  | .assuming h ps => .assuming ((Change.replaceTerm plan).call h) (ps.map move)
  | .proving claim bs ends l r => .proving claim bs ends (specPattern plan l) (specPattern plan r)
  | .absent x t => .absent x (specPattern plan t)
  | .each c x p => .each c x (move p)

def conclusion : Goal → Goal
  | .judgment c => .judgment ((Change.replaceTerm plan).call c)
  | .equation l r => .equation (specPattern plan l) (specPattern plan r)
  | .rewriting l r => .rewriting (specPattern plan l) (specPattern plan r)

def occurrence (v : MetavariableOccurrence) :=
  {v with arguments := v.arguments.map (specPattern plan)}

def rule (r : Rule S) : Rule S :=
  {r with
    hypotheses := r.hypotheses.map (move plan)
    goal := conclusion plan r.goal
    instances := r.instances.map fun i => {i with head := renameName old.label new.label i.head}
    bindings := r.bindings.map fun s => {s with occurrences := s.occurrences.map (occurrence plan)}
    remainders := r.remainders.map (occurrence plan)}

def transport (s : Written Rule) : Written Rule := ⟨s.names,s.distinct,rule plan s.body⟩

theorem path {r : Rule S} {i : Nat} {bs ends x y}
    (used : r.hypotheses[i]? = some (.proving .path bs ends x y)) :
    (rule plan r).hypotheses[i]? =
      some (.proving .path bs ends (specPattern plan x) (specPattern plan y)) := by
  simp [rule,List.getElem?_map,used,move]

theorem under (x : Option String) (p : Pattern) :
    specPattern plan (.lambda x p) = .lambda x (specPattern plan p) :=
  Change.under_binder plan x p

theorem at_head (xs : List Pattern) :
    specPattern plan (.apply old.label xs) = .apply new.label (planArgAction plan
      (xs.map (specPattern plan))) :=
  Change.at_constructor plan xs

def grammar (b : Scope) : Syntax.LanguageDef.Source :=
  Syntax.LanguageDef.Source.ofRows "" (b.sorts.map (·.head)) (b.constructors.filterMap profile) [] []

def applications (b : Scope) := b.rules.flatMap fun s => operands s.body

/-- An annotation on a constructor use has an ordinal in term preorder.
An imported binding has an address in its original rule. A permutation
can change either one. Name changes with fixed ports preserve both.
Only unannotated clauses can use a permutation without relocation. -/
def stable (old new : GrammarRule) (r : Rule S) : Bool :=
  let mentions := fun name => (operands r).any fun p => (allApplies p).any (·.1 == name)
  let addressed := r.instances.any fun i => i.head == old.label || i.head == new.label
  let merges := old.label != new.label && addressed && mentions new.label
  (r.instances.isEmpty && r.bindings.isNone && r.remainders.isEmpty) ||
    !mentions old.label ||
    (!merges && old.params.map paramName == new.params.map paramName)

structure Checked (b : Scope) (row : Replacement) where
  source : Written Constructor
  old : GrammarRule
  output : Written Constructor
  new : GrammarRule
  selected : b.constructors.filter (fun t => t.body.label == row.old) = [source]
  fresh : ∀ t ∈ b.constructors, t.body.label = row.rule.label → t.body.label = row.old
  before : profile source = some old
  issued : declaration source row.rule = some output
  after : profile output = some new
  plan : ReplacementPlan old new
  named : namedArguments? old new
  arities : (applications b).all fun p =>
    (checkPatternArity (replacementSourceArities (grammar b).terms old new) p).isOk
  positions : b.rules.all fun s => stable old new s.body

/-- The receiving signature has no column for evaluation policies or
collection algebra. Such declarations need the ordinary interpretation
with its laws. A named reordering needs no new collection equations. -/
def prepare (b : Scope) (row : Replacement) : Decode (Checked b row) := do
  let key := row.old
  let proposal := row.rule
  unless proposal.algebra?.isNone && proposal.evalPolicy?.isNone do
    throw s!"{proposal.label} carries additional operations or equations"
  if (collectionParameterKind proposal).isSome && proposal.collectionRepresentation == .wrapped then
    throw s!"{proposal.label} requires an explicit collection representation"
  match selected : b.constructors.filter (fun t => t.body.label == key) with
  | [src] =>
    if fresh : ∀ t ∈ b.constructors, t.body.label = proposal.label → t.body.label = key then
      match before : profile src with
      | none => throw s!"{key} needs a replacement at a parameterized sort"
      | some a =>
        match issued : declaration src proposal with
        | none => throw s!"unsupported field in the replacement of {key}"
        | some out =>
          match after : profile out with
          | none => throw s!"unrepresentable signature of {proposal.label}"
          | some z =>
            if named : namedArguments? a z then
              let some plan := buildReplacementPlan a z | throw s!"incompatible slots at {key}"
              if arities : (applications b).all fun p =>
                  (checkPatternArity (replacementSourceArities (grammar b).terms a z) p).isOk then
                if positions : b.rules.all (fun s => stable a z s.body) then
                  return ⟨src,a,out,z,selected,fresh,before,issued,after,plan,named,arities,positions⟩
                throw s!"reordering {key} requires relocation of explicit annotations"
              else throw s!"incorrect operand count in the scope of {key}"
            else throw s!"replacement of {key} must preserve its named arguments"
    else throw s!"a constructor named {proposal.label} is already in scope"
  | _ => throw s!"expected exactly one declaration of {key}"

variable {b : Scope} {row : Replacement}

namespace Checked

variable (p : Checked b row)

def operation (r : Written Constructor) :=
  if r.body.label = row.old then p.output else r

def result : Scope :=
  {b with constructors := b.constructors.map p.operation, rules := b.rules.map (transport p.plan)}

theorem found : p.source ∈ b.constructors ∧ p.source.body.label = row.old := by
  have inside : p.source ∈ b.constructors.filter (fun t => t.body.label == row.old) :=
    p.selected.symm ▸ List.mem_singleton_self _
  exact ⟨(List.mem_filter.mp inside).1,beq_iff_eq.mp (List.mem_filter.mp inside).2⟩

theorem labels : p.old.label = row.old ∧ p.new.label = row.rule.label :=
  ⟨(profile_name p.before).trans p.found.2,
    (profile_name p.after).trans (declaration_shape p.issued).2.1⟩

theorem constructor_at {i : Nat} {s : Written Constructor} (pos : b.constructors[i]? = some s) :
    p.result.constructors[i]? = some (p.operation s) ∧ (p.operation s).names = s.names ∧
      (p.operation s).body.label = renameName row.old row.rule.label s.body.label := by
  refine ⟨by simp [result,List.getElem?_map,pos],?_⟩
  by_cases chosen : s.body.label = row.old
  · have member : s ∈ b.constructors.filter (fun t => t.body.label == row.old) :=
      List.mem_filter.mpr ⟨List.mem_of_getElem? pos,beq_iff_eq.mpr chosen⟩
    rw [p.selected,List.mem_singleton] at member
    have same := declaration_shape p.issued
    rw [operation,ite_eq_left chosen]
    exact ⟨same.1.trans (congrArg Written.names member.symm),by simp [renameName,chosen,same.2.1]⟩
  · rw [operation,ite_eq_right chosen]
    simp [renameName,chosen]

theorem rule_at {i : Nat} {s : Written Rule} (pos : b.rules[i]? = some s) :
    p.result.rules[i]? = some (transport p.plan s) := by
  simp [result,List.getElem?_map,pos]

theorem retained :
    p.result.sorts = b.sorts ∧ p.result.judgments = b.judgments ∧
      p.result.rules.map (fun s => (s.body.label,s.names)) = b.rules.map (fun s => (s.body.label,s.names)) := by
  exact ⟨rfl,rfl,by simp [result,transport,rule,Function.comp_def]⟩

private theorem no_policy {s : Written Constructor} {g : GrammarRule} (ok : profile s = some g) :
    g.algebra? = none := by
  obtain ⟨t,_,next⟩ := Option.bind_eq_some_iff.mp ok
  cases t <;> try contradiction
  obtain ⟨_,_,done⟩ := Option.bind_eq_some_iff.mp next
  cases done; rfl

theorem signature : ReplacementTransport.Signature (grammar b) (grammar p.result) p.old p.new := by
  have before : p.old ∈ (grammar b).terms :=
    List.mem_filterMap.mpr ⟨p.source,p.found.1,p.before⟩
  have unchanged {s : Written Constructor} {g : GrammarRule} (ok : profile s = some g) :
      renameUnitReferences p.old.label p.new.label g = g := by
    have same := no_policy ok
    cases g
    simp only at same
    subst_vars
    rfl
  refine ⟨before,?_,?_,?_⟩
  · intro r mem label
    obtain ⟨s,hs,formed⟩ := List.mem_filterMap.mp mem
    have old := (profile_name formed).symm.trans (label.trans p.labels.1)
    have member : s ∈ b.constructors.filter (fun t => t.body.label == row.old) :=
      List.mem_filter.mpr ⟨hs,beq_iff_eq.mpr old⟩
    rw [p.selected,List.mem_singleton] at member
    subst s
    exact Option.some.inj (formed.symm.trans p.before)
  · rw [unchanged p.after]
    refine List.mem_filterMap.mpr ⟨p.output,List.mem_map.mpr ⟨p.source,p.found.1,?_⟩,p.after⟩
    rw [operation,ite_eq_left p.found.2]
  · intro r mem diff
    obtain ⟨s,hs,formed⟩ := List.mem_filterMap.mp mem
    rw [unchanged formed]
    refine List.mem_filterMap.mpr ⟨s,List.mem_map.mpr ⟨s,hs,?_⟩,formed⟩
    rw [operation,ite_eq_right (fun eq => diff ((profile_name formed).trans (eq.trans p.labels.1.symm)))]

/-- Every checked replacement transports open ordinary terms between
the two actual projections, throughout the same bound context. -/
theorem carries {free Γ x a} (formed : WellSorted.HasType (grammar b) free Γ x a) :
    WellSorted.HasType (grammar p.result) free Γ (specPattern p.plan x) a :=
  ReplacementTransport.typed p.signature p.plan p.named Γ formed

theorem arity {x : Pattern} (used : x ∈ applications b) :
    ArityWellFormed (replacementSourceArities (grammar b).terms p.old p.new) x :=
  (SignatureInterpretation.checkPatternArity_isOk_iff ..).mp (List.all_eq_true.mp p.arities x used)

/-- Each operand moved by the rule action agrees with application of
the source signature morphism, including under object binders. -/
theorem interprets {x : Pattern} (used : x ∈ applications b) :
    ∃ (present : (p.old.label,p.old.params.length) ∈
          SignatureInterpretation.declaredArities (grammar b).terms)
      (fresh : ∀ r ∈ (grammar b).terms, r.label = p.new.label → r.label = p.old.label),
      SignatureInterpretation.applyErased
        (SignatureInterpretation.replacementErasedMor (grammar b).terms p.old p.new p.plan present fresh) x =
          .ok (specPattern p.plan x) := by
  have present : (p.old.label,p.old.params.length) ∈
      SignatureInterpretation.declaredArities (grammar b).terms :=
    List.mem_map.mpr ⟨_,p.signature.selected,rfl⟩
  have fresh : ∀ r ∈ (grammar b).terms, r.label = p.new.label → r.label = p.old.label := by
    intro g mem same
    obtain ⟨s,member,slot⟩ := List.mem_filterMap.mp mem
    have eq := (profile_name slot).symm.trans (same.trans p.labels.2)
    exact (profile_name slot).trans ((p.fresh s member eq).trans p.labels.1.symm)
  exact ⟨present,fresh,InterpretationAgreement.applyErased_ofReplacement_eq _ _ _ p.plan
    present fresh x (p.arity used)⟩

end Checked

def apply (b : Scope) (row : Replacement) := (prepare b row).map Checked.result

theorem accepted {target : Scope} :
    apply b row = .ok target ↔ ∃ p : Checked b row, prepare b row = .ok p ∧ p.result = target := by
  unfold apply
  cases prepare b row <;> simp [Except.map]

#print axioms Checked.constructor_at
#print axioms Checked.rule_at
#print axioms Checked.retained
#print axioms Checked.carries
#print axioms Checked.interprets
#print axioms path

end Mettapedia.GSLT.LanguageDef.ModuleSource.ParametricReplacements
