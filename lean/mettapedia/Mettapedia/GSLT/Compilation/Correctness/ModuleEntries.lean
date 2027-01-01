module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleReadings
public import Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ApplicationContexts

/-!
# Entry selection before choosing a rule formation

An entry is the result of applying an actual module theory. Its value
retains qualified declarations and shared imports. The ordinary language
representation includes scope resolution, explicit substitutions and
collection kinds. No proposal for the variable sorts is needed to
identify that language.

There is also a projection to the ordinary sorted elaborator. Its
successful results keep the entire ordered list of rewrite judgments,
changing only the typing and dependency annotations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar

open Mettapedia.GSLT.Parsing.ClassAwareParserPackCertificate (Certificate)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.LogicExtension (layer)
open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source LogicRelationDecl RewriteRule Equation)
open TypedSourceContexts (ruleBody equationBody Contexts checkWithContexts checkWithContexts_ordered)

structure Assembled where
  files : Files Document
  name : String
  value : Value

namespace Assembled

abbrev written (E : Assembled) := represent E.name E.value

/-- Independent view of the evaluator's actions. The selected closure
is looked up in the assembled environment and invoked with precisely
the argument expressions of the entry. -/
def Selected (E : Assembled) (policy : ApplicationPolicy) : Prop :=
  let imports := presentations E.files.library
  let root := E.files.main.presentation
  ∃ path args scope closure counter,
    root.entry = some (path,args) ∧
    theoriesOf imports (imports.length + 1) root policy = .ok scope ∧
    lookupTheory {theories := scope} path = .ok closure ∧
    (evalExpr {theories := scope} 0 (.apply path args)).run 0 = .ok (E.value,counter) ∧
    closure.name = E.name

def choose (docs : Files Document) (policy : ApplicationPolicy) : Option Assembled :=
  (withEntry (presentations docs.library) docs.main.presentation
    (fun name v => .ok (Assembled.mk docs name v)) policy).toOption

theorem choose_iff (docs : Files Document) (policy : ApplicationPolicy) (E : Assembled) :
    choose docs policy = some E ↔ docs = E.files ∧ E.Selected policy := by
  obtain ⟨ds,name,v⟩ := E
  let lib := presentations docs.library
  let root := docs.main.presentation
  cases h : root.entry with
  | none =>
    constructor
    · intro yes
      change docs.main.presentation.entry = none at h
      simp [choose,withEntry,h,Except.toOption] at yes
    · rintro ⟨rfl,p,args,ts,c,n,ok,_⟩
      exact nomatch h.symm.trans ok
  | some e =>
    obtain ⟨path,args⟩ := e
    change docs.main.presentation.entry = some (path,args) at h
    constructor
    · intro yes
      unfold choose withEntry at yes
      rw [h] at yes
      cases openScope : theoriesOf lib (lib.length+1) root policy with
      | error err =>
        simp [applyTheory, root, lib, openScope, Except.toOption, bind, Except.bind] at yes
      | ok scope =>
        cases found : lookupTheory {theories := scope} path with
        | error err =>
          simp [applyTheory, root, lib, openScope, found, Except.toOption, bind, Except.bind] at yes
        | ok c =>
          cases run : evalExpr {theories := scope} 0 (.apply path args) 0 with
          | error err =>
            simp [applyTheory, root, lib, openScope, found, StateT.run', run, Except.toOption,
              bind, Except.bind] at yes
          | ok result =>
            obtain ⟨x,n⟩ := result
            have same : Assembled.mk docs c.name x = Assembled.mk ds name v := by
              simpa [applyTheory, root, lib, openScope, found, StateT.run', run,
                Except.toOption, bind, Except.bind, pure, Except.pure] using yes
            obtain ⟨rfl,rfl,rfl⟩ := Assembled.mk.inj same
            exact ⟨rfl,path,args,scope,c,n,h,openScope,found,run,rfl⟩
    · rintro ⟨rfl,p,as,ts,c,n,entry,openScope,found,run,owner⟩
      change docs.main.presentation.entry = some (p,as) at entry
      change evalExpr {theories := ts} 0 (.apply p as) 0 = .ok (v,n) at run
      change c.name = name at owner
      simp [choose,withEntry,applyTheory,entry,openScope,found,StateT.run',run,owner,
        Except.toOption,bind,Except.bind,pure,Except.pure]

/-- The selected value is the one the standard elaborator subsequently
annotates. Failure of its choice of annotations is separate from failure
to select a document or to assemble its imports. -/
theorem selection_sort (E : Assembled) {policy : ApplicationPolicy} (h : E.Selected policy) :
    elaborateWithLogic (presentations E.files.library) E.files.main.presentation policy =
      elaborateValue E.name E.value := by
  obtain ⟨path,args,ts,c,n,root,scope,found,run,owner⟩ := h
  change evalExpr {theories := ts} 0 (.apply path args) 0 = .ok (E.value,n) at run
  simp [elaborateWithLogic,withEntry,applyTheory,root,scope,found,StateT.run',run,owner,
    bind,Except.bind,pure,Except.pure]

/-- An annotation retains every occurrence and its entire judgment.
Only inferred typing contexts and read specifications may vary. -/
structure Annotates (E : Assembled) (addressed l : LanguageDef.Source) : Prop where
  checked : ContextualApplications.language E.written = .ok addressed
  types : l.types = (interpreted E.written addressed).types
  constructors : l.terms = (interpreted E.written addressed).terms
  laws : l.equations.map equationBody = (interpreted E.written addressed).equations.map equationBody
  rules : l.rewrites.map ruleBody = (interpreted E.written addressed).rewrites.map ruleBody
  lawCount : l.equations.length = E.written.equations.length
  ruleCount : l.rewrites.length = E.written.rewrites.length

private theorem fixed {α β} {R : α → α → Prop} {xs ys : List α} (f : α → β)
    (h : List.Forall₂ R xs ys) (agree : ∀ a b, R a b → f b = f a) :
    ys.map f = xs.map f := by
  induction h with
  | nil => rfl
  | cons head _ tail => exact congrArg₂ List.cons (agree _ _ head) tail

theorem standard (E : Assembled) (output : layer.Total)
    (h : elaborateValue E.name E.value = .ok output) :
    ∃ addressed, E.Annotates addressed output.1 := by
  obtain ⟨addressed,input,read,inferred,installed,_⟩ := elaborateValue_ok h
  obtain ⟨_,middle,_,eqs,rs,_⟩ := inferSorts_spec inferred
  obtain ⟨first,laws⟩ := inferEquationSorts_spec eqs
  obtain ⟨last,rules⟩ := inferRuleSorts_spec rs
  refine ⟨addressed,read,installed.types.trans ?_,installed.terms.trans ?_,?_,?_,
    installed.equations.length_eq.symm.trans installed.lawsLength.symm,
    installed.rewrites.length_eq.symm.trans installed.rulesLength.symm⟩
  · rw [last,first]
  · rw [last,first]
  · refine (fixed equationBody installed.equations (by rintro _ _ ⟨_,_,rfl⟩; rfl)).trans ?_
    have stored : input.1.equations = middle.equations := by rw [last]
    rw [stored]
    exact fixed equationBody laws (by rintro _ _ ⟨_,_,rfl⟩; rfl)
  · refine (fixed ruleBody installed.rewrites (by rintro _ _ ⟨_,_,rfl⟩; rfl)).trans ?_
    have unchanged : middle.rewrites = (interpreted E.written addressed).rewrites := by rw [first]
    rw [← unchanged]
    exact fixed ruleBody rules (by rintro _ _ ⟨_,_,rfl⟩; rfl)

end Assembled

/-- Each selected application has one interpreted language. Selection
is partial only before the reader has checked all written applications. -/
structure Entry extends Assembled where
  language : LanguageDef.Source
  checked : ContextualApplications.language toAssembled.written = .ok language

namespace Entry

abbrev Selected (E : Entry) (policy : ApplicationPolicy) : Prop :=
  E.toAssembled.Selected policy

def resolve (a : Assembled) : Option Entry :=
  match h : ContextualApplications.language a.written with
  | .error _ => none
  | .ok l => some ⟨a,l,h⟩

theorem resolve_iff (a : Assembled) (e : Entry) : resolve a = some e ↔ a = e.toAssembled := by
  obtain ⟨b,l,ok⟩ := e
  constructor
  · intro h
    unfold resolve at h
    split at h
    · contradiction
    · cases h; rfl
  · intro h
    change a = b at h
    subst a
    unfold resolve
    split <;> rename_i eq
    · rw [ok] at eq; contradiction
    · obtain rfl := Except.ok.inj (ok.symm.trans eq)
      rfl

def choose (docs : Files Document) (policy : ApplicationPolicy) : Option Entry :=
  (Assembled.choose docs policy).bind resolve

theorem choose_iff (docs : Files Document) (policy : ApplicationPolicy) (E : Entry) :
    choose docs policy = some E ↔ docs = E.files ∧ E.Selected policy := by
  simp only [choose,Option.bind_eq_some_iff,resolve_iff,exists_eq_right,Assembled.choose_iff]

theorem selection_sort (E : Entry) {policy : ApplicationPolicy} (h : E.Selected policy) :
    elaborateWithLogic (presentations E.files.library) E.files.main.presentation policy =
      elaborateValue E.name E.value :=
  E.toAssembled.selection_sort h

theorem original (E : Entry) : ContextualApplications.Preserves E.toAssembled.written E.language :=
  ContextualApplications.preserves E.checked

theorem ordered_labels (E : Entry) :
    E.language.rewrites.map (·.name) = E.toAssembled.written.rewrites.map (·.name) ∧
    E.language.equations.map (·.name) = E.toAssembled.written.equations.map (·.name) :=
  E.original.sites

/-- Transfer just the inferred variable types and scope annotations.
An explicitly applied formal already carries its own telescope. -/
def annotatedRule (r a : RewriteRule) : RewriteRule :=
  if r.bindings.isSome then r else {r with typeContext := a.typeContext,bindings := a.bindings}

def annotatedLaw (r a : Equation) : Equation :=
  if r.bindings.isSome then r else {r with typeContext := a.typeContext,bindings := a.bindings}

def infer (E : Entry) (a : LanguageDef.Source) : LanguageDef.Source :=
  {E.language with
    «rewrites» := E.language.rewrites.zipWith annotatedRule a.rewrites
    equations := E.language.equations.zipWith annotatedLaw a.equations}

structure Annotates (E : Entry) (l : LanguageDef.Source) : Prop where
  types : l.types = E.language.types
  constructors : l.terms = E.language.terms
  laws : l.equations.map equationBody = E.language.equations.map equationBody
  rules : l.rewrites.map ruleBody = E.language.rewrites.map ruleBody

private theorem attach {α β} {l r : List α} (apply : α → α → α) (view : α → β)
    (keep : ∀ a b, view (apply a b) = view a) (length : l.length = r.length) :
    (l.zipWith apply r).map view = l.map view := by
  induction l generalizing r with
  | nil => rfl
  | cons a rest ih =>
    cases r with
    | nil => contradiction
    | cons b tail => simp only [List.zipWith_cons_cons, List.map_cons, keep, ih (Nat.succ.inj length)]

/-- The inferred reading carries the same applied language selected by
the syntax reader. This includes spines on relation and freshness calls. -/
theorem installation (E : Entry) (output : layer.Total)
    (ok : elaborateValue E.name E.value = .ok output) :
    E.toAssembled.Annotates E.language output.1 := by
  obtain ⟨addressed,h⟩ := E.toAssembled.standard output ok
  have eq := Except.ok.inj (h.checked.symm.trans E.checked)
  exact eq ▸ h

theorem standard (E : Entry) (output : layer.Total)
    (ok : elaborateValue E.name E.value = .ok output) : E.Annotates (E.infer output.1) := by
  have installed := E.installation output ok
  have original := E.original
  refine ⟨rfl,rfl,?_,?_⟩
  · apply attach annotatedLaw equationBody (by intro a b; unfold annotatedLaw; split <;> rfl)
    exact original.laws.length_eq.symm.trans installed.lawCount.symm
  · apply attach annotatedRule ruleBody (by intro a b; unfold annotatedRule; split <;> rfl)
    exact original.rules.length_eq.symm.trans installed.ruleCount.symm

/-- Reading an occurrence by the index in the returned proof gives
the same written judgment in the unannotated declaration. -/
theorem at_rule {E : Entry} {l : LanguageDef.Source} (h : E.Annotates l)
    (i : Fin l.rewrites.length) :
    (E.language.rewrites.map ruleBody)[i.val]? = some (ruleBody (l.rewrites.get i)) := by
  rw [← h.rules,List.getElem?_map,List.getElem?_eq_getElem i.isLt]
  rfl

inductive Choice where
  | inferred
  | supplied (declared : List LogicRelationDecl) (assignments : Contexts)

structure Annotated where
  language : LanguageDef.Source
  relations : List LogicRelationDecl

/-- The inferred reading is a convenience. Supplied contexts are
checked against the represented module before any sort inference. -/
def annotate (E : Entry) : Choice → Option Annotated
  | .inferred => (elaborateValue E.name E.value).toOption.map
      (fun result => ⟨E.infer result.1,result.2.1.relationDeclarations⟩)
  | .supplied declarations assignments =>
      (checkWithContexts E.language declarations assignments).toOption.map (fun l => ⟨l,declarations⟩)

theorem ordered {E : Entry} {c : Choice} {a : Annotated}
    (h : E.annotate c = some a) : E.Annotates a.language := by
  cases c with
  | inferred =>
    cases ok : elaborateValue E.name E.value with
    | error err => simp [annotate,ok,Except.toOption] at h
    | ok total =>
      simp [annotate,ok,Except.toOption] at h
      subst a
      exact E.standard _ ok
  | supplied decl contexts =>
    cases ok : checkWithContexts E.language decl contexts with
    | error err => simp [annotate,ok,Except.toOption] at h
    | ok l =>
      simp [annotate,ok,Except.toOption] at h
      subst a
      obtain ⟨_,types,terms,equations,rules⟩ := checkWithContexts_ordered ok
      exact ⟨types,terms,equations,rules⟩

end Entry

namespace Reader

variable (R : Reader) (input : Files String) (policy : ApplicationPolicy)

structure Parse where
  imports : List Certificate
  main : Certificate

def entry (p : Parse) : Option Entry :=
  (R.load input p.imports p.main).bind (fun docs => Entry.choose docs policy)

def Selects (E : Entry) : Prop := R.Decodes input E.files ∧ E.Selected policy

theorem entry_iff (E : Entry) :
    (∃ p, R.entry input policy p = some E) ↔ R.Selects input policy E := by
  constructor
  · rintro ⟨⟨cs,c⟩,h⟩
    obtain ⟨docs,read,chosen⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rfl,selected⟩ := (Entry.choose_iff docs policy E).mp chosen
    exact ⟨(R.load_iff _ _).mpr ⟨cs,c,read⟩,selected⟩
  · rintro ⟨decodes,selected⟩
    obtain ⟨cs,c,h⟩ := (R.load_iff input E.files).mp decodes
    exact ⟨⟨cs,c⟩,Option.bind_eq_some_iff.mpr ⟨_,h,
      (Entry.choose_iff _ _ _).mpr ⟨rfl,selected⟩⟩⟩

end Reader

end Mettapedia.GSLT.Compilation.Correctness.ModuleGrammar
