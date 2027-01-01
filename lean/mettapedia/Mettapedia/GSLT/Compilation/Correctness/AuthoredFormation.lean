module

public import Mettapedia.GSLT.Compilation.Correctness.BinderSupport
public import Mettapedia.GSLT.Compilation.Correctness.ModuleSearch

/-!
# Certifying the declarations of an authored module

The reader supplies the selected theory application. A sort proposer
can annotate its formal variables, but only the written syntax can
supply an explicit argument list. A single pass issues one declaration
for each selected position, preserving the original labels, endpoints
and ordered premises. An entry can have many admissible formations.

The sort of each projected variable is checked in its own local scope.
The output is still a language definition. The public step can read
the result directly, including a nontrivial exchange of binders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open LbnfDecode (Decode)
open ModuleGrammar (Entry)
open TypedSourceContexts (ruleBody equationBody)
open TypedOccurrenceReader (Reading Annotations)
open ScopedEquationExecution (orientedRule)

variable {l : LanguageDef.Source} (e : Entry) (R : Reading l)

/-- Both the original and the annotated presentation are admissible
inputs. The annotation is checked against the selected application. -/
inductive Input (e : Entry) : LanguageDef.Source → Prop where
  | source : Input e e.language
  | annotation (choice : Entry.Choice) (a : Entry.Annotated)
      (seen : e.annotate choice = some a) : Input e a.language

theorem Input.body (seen : Input e l) : e.Annotates l := by
  cases seen with
  | source => exact ⟨rfl,rfl,rfl,rfl⟩
  | annotation _ _ h => exact Entry.ordered h

open CoreReduction (ordinaryAt)

def ordinary (r : RewriteRule) (actual : RuleBindingSpec) : Bool :=
  let base := BinderArguments.explicit r.bindings
  (actual.occurrences.drop base.occurrences.length).all (ordinaryAt r)

/-- A captured argument can coexist with an explicit permutation on
another variable. A declaration on the former would force the call
to happen at the written address, losing its inherited telescope. -/
def supplement (r : RewriteRule) (actual : RuleBindingSpec) : RuleBindingSpec :=
  let base := BinderArguments.explicit r.bindings
  let uses := actual.occurrences.drop base.occurrences.length
  let needed := (uses.filter (fun u => !ordinaryAt r u)).map (·.name)
  { dependencies := base.dependencies ++
      ((actual.dependencies.drop base.dependencies.length).filter (fun d => needed.contains d.1))
    occurrences := base.occurrences ++ uses.filter (fun u => needed.contains u.name) }

theorem supplement_keeps_written (r : RewriteRule) (actual : RuleBindingSpec) :
    (BinderArguments.explicit r.bindings).dependencies <+: (supplement r actual).dependencies ∧
    (BinderArguments.explicit r.bindings).occurrences <+: (supplement r actual).occurrences :=
  ⟨⟨_,rfl⟩,⟨_,rfl⟩⟩

/-- An explicit declaration is never removed. Its inferred complement
only needs spelling out if the default projection would change a use. -/
def binding (r : RewriteRule) (actual : RuleBindingSpec) : Option RuleBindingSpec :=
  if ordinary r actual then r.bindings else some (supplement r actual)

theorem omitted_iff (r : RewriteRule) (actual : RuleBindingSpec) :
    binding r actual = none ↔ r.bindings = none ∧ ordinary r actual := by
  unfold binding
  split <;> simp_all

theorem retained {r : RewriteRule} {b : RuleBindingSpec} (present : r.bindings = some b)
    (actual : RuleBindingSpec) : (binding r actual).isSome := by
  unfold binding
  split <;> simp [present]

def contexts (original supplied : TypedSourceContexts.Context) : Bool :=
  original.all (fun ⟨x,t⟩ => supplied.lookup x == some t)

theorem contexts_iff (original supplied : TypedSourceContexts.Context) :
    contexts original supplied ↔ ∀ x t, (x,t) ∈ original → supplied.lookup x = some t := by
  simp [contexts]

/-- The presented syntax with all its written collection heads. Use
one checked presentation for the whole family of declarations. -/
abbrev Spelling (e : Entry) := {l : LanguageDef.Source // l = e.labelled}

def spelling : Spelling e := ⟨e.labelled,rfl⟩

structure RuleSite where
  selection : R.Selection
  original : RewriteRule
  source : e.language.rewrites[selection.position.val]? = some original
  sortContext : contexts original.typeContext (selection.result.source.typeContext ++ selection.annotations.extra)
  carrier : e.RespectsAt l selection.position.val selection.annotations.collections
  arguments : RuleBindingSpec
  accepted : BinderArguments.rewrite e selection = .ok arguments

def rule (source : Spelling e) (s : R.Selection) : Decode (RuleSite e R) := do
  match found : e.language.rewrites[s.position.val]? with
  | none => throw "unknown source declaration"
  | some original =>
    if typed : contexts original.typeContext (s.result.source.typeContext ++ s.annotations.extra) then
      if kept : e.permitsAt l source.val s.position.val s.annotations.collections then
        match ok : BinderArguments.rewrite e s with
        | .error msg => throw msg
        | .ok spec =>
          have carrier := (e.retainsAt_iff l s.position.val s.annotations.collections).mp
            (by simpa only [Entry.retainsAt,source.property] using kept)
          return ⟨s,original,found,typed,carrier,spec,ok⟩
      else throw s!"a collection head changed at {original.name}"
    else throw s!"an argument of {original.name} has changed sort"

def RuleSite.output (p : RuleSite e R) : RewriteRule :=
  {p.original with
    typeContext := p.selection.result.source.typeContext ++ p.selection.annotations.extra
    bindings := binding p.original p.arguments}

structure LawSite where
  position : Fin l.equations.length
  original : Equation
  written : Equation
  raw : e.language.equations[position.val]? = some original
  labelled : e.labelled.equations[position.val]? = some written
  formation : EquationFormation.ReadingAt R ⟨written,original⟩ (l.equations.get position)
  sortContext : contexts original.typeContext
    ((l.equations.get position).typeContext ++ formation.choice.annotations.extra)
  arguments : RuleBindingSpec
  accepted : BinderArguments.equation formation = .ok arguments

def law (i : Fin l.equations.length) (original written : Equation)
    (raw : e.language.equations[i.val]? = some original)
    (labelled : e.labelled.equations[i.val]? = some written)
    (record : EquationFormation.ReadingAt R ⟨written,original⟩ (l.equations.get i)) :
    Decode (LawSite e R) :=
  if typed : contexts original.typeContext ((l.equations.get i).typeContext ++ record.choice.annotations.extra) then
    match ok : BinderArguments.equation record with
    | .error msg => .error msg
    | .ok spec => .ok ⟨i,original,written,raw,labelled,record,typed,spec,ok⟩
  else .error s!"an argument of {original.name} has changed sort"

def LawSite.output (p : LawSite e R) : Equation :=
  {p.original with
    typeContext := (l.equations.get p.position).typeContext ++ p.formation.choice.annotations.extra
    bindings := binding (orientedRule p.original .forward) p.arguments}

/-- The declaration lists distinguish two sites with the same label.
Every site is checked at its original ordinal. -/
structure Plan where
  rules : List (RuleSite e R)
  laws : List (LawSite e R)
  orderedRules : rules.map (·.selection.position.val) = List.range e.language.rewrites.length
  orderedLaws : laws.map (·.position.val) = List.range e.language.equations.length

def plan (rules : List (RuleSite e R)) (laws : List (LawSite e R)) : Decode (Plan e R) :=
  if rs : rules.map (·.selection.position.val) = List.range e.language.rewrites.length then
    if qs : laws.map (·.position.val) = List.range e.language.equations.length then .ok ⟨rules,laws,rs,qs⟩
    else .error "not every equation was read at its own position"
  else .error "not every rewrite was read at its own position"

variable {e R}

def Plan.presentation (p : Plan e R) : LanguageDef.Source :=
  {e.language with
    «rewrites» := p.rules.map (RuleSite.output e R)
    equations := p.laws.map (LawSite.output e R)}

/-- A local freshness condition has already selected the permitted
arguments. Only the remaining premises are operational calls. -/
def RuleSite.emitted (p : RuleSite e R) : RewriteRule :=
  let written := RuleSite.output e R p
  let body := LocalFreshness.attach .rewrite p.original written.bindings
  {body with typeContext := written.typeContext}

def LawSite.emitted (p : LawSite e R) : Equation :=
  let written := LawSite.output e R p
  let body := LocalFreshness.attachEquation p.original written.bindings
  {body with typeContext := written.typeContext}

def Plan.language (p : Plan e R) : LanguageDef.Source :=
  {e.language with
    «rewrites» := p.rules.map RuleSite.emitted
    equations := p.laws.map LawSite.emitted}

private theorem fixed {α β γ : Type} (src : List α) (issued : List β) (index : β → Nat)
    (observe written : α → γ) (out : β → α) (original : β → α)
    (ordered : issued.map index = List.range src.length)
    (address : ∀ i, src[index i]? = some (original i))
    (preserves : ∀ i, observe (out i) = written (original i)) :
    (issued.map out).map observe = src.map written := by
  have count : issued.length = src.length := by simpa using congrArg List.length ordered
  apply List.ext_getElem (by simp [count])
  intro i left right
  have hi : i < issued.length := by simpa using left
  have hj : i < src.length := by simpa using right
  have location := congrArg (fun xs => xs[i]?) ordered
  have atIndex : index issued[i] = i := by
    simpa [List.getElem?_map,hi,hj] using location
  have same := address issued[i]
  rw [atIndex,List.getElem?_eq_getElem hj] at same
  simp only [List.getElem_map,preserves,Option.some.inj same]

theorem Plan.authored (p : Plan e R) : e.Annotates p.presentation := by
  refine ⟨rfl,rfl,?_,?_⟩
  · exact fixed e.language.equations p.laws (·.position.val) equationBody equationBody
      (LawSite.output e R) (·.original) p.orderedLaws (·.raw) (fun _ => rfl)
  · exact fixed e.language.rewrites p.rules (·.selection.position.val) ruleBody ruleBody
      (RuleSite.output e R) (·.original) p.orderedRules (·.source) (fun _ => rfl)

/-- The receiving program has exactly the original operands and the
premises left after resolving local binder dependencies. -/
theorem Plan.projected (p : Plan e R) :
    p.language.rewrites.map ruleBody = e.language.rewrites.map LocalFreshness.rule ∧
    p.language.equations.map equationBody = e.language.equations.map LocalFreshness.law := by
  constructor
  · exact fixed e.language.rewrites p.rules (·.selection.position.val) ruleBody LocalFreshness.rule
      RuleSite.emitted (·.original) p.orderedRules (·.source) (fun _ => rfl)
  · exact fixed e.language.equations p.laws (·.position.val) equationBody LocalFreshness.law
      LawSite.emitted (·.original) p.orderedLaws (·.raw) (fun _ => rfl)

/-- One position for each source rewrite and one for each law. -/
theorem Plan.counts (p : Plan e R) :
    p.language.rewrites.length = e.language.rewrites.length ∧
    p.language.equations.length = e.language.equations.length := by
  exact ⟨by simpa using congrArg List.length p.projected.1,
    by simpa using congrArg List.length p.projected.2⟩

/-- Check the result using its own declarations, in their original
order. A proposal with inconsistent slots cannot be used to replay. -/
def Plan.read (p : Plan e R) : Decode (Reading p.language) :=
  TypedOccurrenceReader.read p.language R.relations


/-- The declarations before recognition contain choices only. The
source and all inferred occurrence terms are recovered by the reader. -/
structure LawOffer {l : LanguageDef.Source} (R : Reading l) where
  position : Nat
  annotations : Annotations l
  arguments : EquationFormation.Types R

structure Offers {l : LanguageDef.Source} (R : Reading l) where
  rules : List (ModuleReplay.Offer R)
  laws : List (LawOffer R)

def recogniseRule (e : Entry) (R : Reading l) (source : Spelling e) (data : ModuleReplay.Offer R) :
    Decode (RuleSite e R) := do
  let some choice := ModuleReplay.accept R data | throw s!"invalid formation at rewrite {data.position}"
  rule e R source choice

def recogniseLaw (e : Entry) (R : Reading l) (source : Spelling e) (data : LawOffer R) :
    Decode (LawSite e R) := do
  if ix : data.position < l.equations.length then
    let i := Fin.mk data.position ix
    match raw : e.language.equations[i.val]?, labelled : source.val.equations[i.val]? with
    | some original,some written =>
      let formed ← EquationFormation.atSorts R ⟨written,original⟩ (l.equations.get i)
        data.annotations data.arguments
      law e R i original written raw (source.property ▸ labelled) formed
    | _,_ => throw s!"no such source law {i.val}"
  else throw s!"invalid law position {data.position}"

def assemble (e : Entry) (R : Reading l) (data : Offers R) : Decode (Plan e R) := do
  let source := spelling e
  let rs ← data.rules.mapM (recogniseRule e R source)
  let qs ← data.laws.mapM (recogniseLaw e R source)
  plan e R rs qs

/-- An installation carries a checked declaration for every position.
The receiver uses the signature of these emitted declarations. -/
structure Installation (e : Entry) where
  input : LanguageDef.Source
  origin : Input e input
  proposals : Reading input
  chosen : Plan e proposals
  receiver : Reading chosen.language
  received : chosen.read = .ok receiver

def install {e : Entry} (fromEntry : Input e l) (p : Plan e R) : Decode (Installation e) :=
  match ok : p.read with
  | .error msg => .error msg
  | .ok r => .ok ⟨l,fromEntry,R,p,r,ok⟩

def certify {e : Entry} (fromEntry : Input e l) (R : Reading l) (data : Offers R) :
    Decode (Installation e) := do
  install fromEntry (← assemble e R data)

theorem Installation.signature (c : Installation e) :
    c.receiver.relations = c.proposals.relations :=
  ((Entry.reading_iff ⟨c.chosen.language,c.proposals.relations⟩ c.receiver).mp c.received).1

theorem Installation.labels (c : Installation e) :
    c.chosen.language.rewrites.map (·.name) = e.toAssembled.written.rewrites.map (·.name) ∧
    c.chosen.language.equations.map (·.name) = e.toAssembled.written.equations.map (·.name) := by
  rw [← e.ordered_labels.1,← e.ordered_labels.2]
  exact ⟨by simpa only [List.map_map,Function.comp_def,ruleBody,LocalFreshness.rule,LocalFreshness.project,LocalFreshness.attach] using
    congrArg (List.map Prod.fst) c.chosen.projected.1,
    by simpa only [List.map_map,Function.comp_def,equationBody,LocalFreshness.law,LocalFreshness.projectEquation,
      LocalFreshness.attachEquation,LocalFreshness.attach] using
    congrArg (List.map Prod.fst) c.chosen.projected.2⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.Plan.authored
#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.Plan.counts

#print axioms Mettapedia.GSLT.Compilation.Correctness.AuthoredFormation.Plan.projected
