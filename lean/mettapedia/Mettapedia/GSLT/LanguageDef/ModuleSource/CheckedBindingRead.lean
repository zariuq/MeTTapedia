module

public import Mettapedia.GSLT.LanguageDef.CanonicalPresentation
public import Mettapedia.GSLT.LanguageDef.LogicExtension
public import Mettapedia.OSLF.MeTTaIL.CoreLanguageDef
public import Mettapedia.Data.List.ExceptMapM

/-! # Checking a source row before erasing its binder names

An equation can have a variable on only one side. When the source has no object binders, deriving a declaration from the forward side would impose an unnecessary production condition on this variable. An already de Bruijn row may also carry an explicit declaration; it must still be admitted for the actual row.

The core determines occurrence arguments for named and anonymous object binders when their declaration is implicit. A failed reading retains the error and the offending row.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead

open Mettapedia.OSLF.MeTTaIL
open Syntax
open CoreReduction (Failure canonicalGrammar reduceRule)
open RuleBinding (admittedFor dependencySortsDeclared)
open CaptureBindingSpec (canonicalDeclaration)
open ScopedEquationExecution (orientedRule)
open SchemaSortInference (inferRuleTypeContext inferEquationTypeContext)

abbrev Kind := CoreReduction.Direction

/-- Infer the sorts of the core reading against the selected relation signatures. -/
def namedRow (kind : Kind) (signatures : List LogicRelationDecl) (grammar : LanguageDef.Source)
    (row : RewriteRule) : Except Failure RewriteRule := do
  let sorts := match kind with
    | .rewrite => inferRuleTypeContext grammar signatures
    | .equation => fun r => inferEquationTypeContext grammar signatures
        ⟨r.name, r.typeContext, r.premises, r.left, r.right, r.bindings⟩
  let core ← reduceRule grammar sorts ⟨row.name, row.typeContext, row.premises, row.left, row.right, kind⟩
  return ⟨row.name, core.typeContext, core.premises, core.left, core.right, some core.bindings⟩

theorem named_rewrite_empty (grammar : LanguageDef.Source) (row : RewriteRule) :
    namedRow .rewrite [] grammar row = CoreReduction.readRewrite grammar row := rfl

theorem named_equation_empty (grammar : LanguageDef.Source) (e : Equation) :
    namedRow .equation [] grammar (orientedRule e .forward) =
      (CoreReduction.readEquation grammar e).map (fun r => orientedRule r .forward) := by
  unfold namedRow CoreReduction.readEquation
  dsimp only [orientedRule]
  cases reduceRule grammar _ _ <;> rfl

/-- The declarations executed on this row must use actual sites, in-scope
arguments and declared dependency sorts. -/
def valid (grammar : LanguageDef.Source) (row : RewriteRule) (d : Option RuleBindingSpec) : Bool :=
  d.all fun spec => admittedFor row spec && dependencySortsDeclared grammar spec

open CoreReduction (outer fromCore written_arguments)

theorem outer_admitted {g : LanguageDef.Source} {r : RewriteRule} {d : Option RuleBindingSpec}
    (ok : valid g r d = true) : d.map (outer r) = d := by
  cases d with
  | none => rfl
  | some spec =>
    change (admittedFor r spec && dependencySortsDeclared g spec) = true at ok
    simp only [admittedFor,Bool.and_eq_true] at ok
    simp [outer,ok.1.1.1.2]

/-- A binder-free row cannot depend on an object binder. A row expressed
in de Bruijn syntax with a supplied specification already states how its
occurrences depend on binders. An anonymous binder without a specification
still requires the core's occurrence reading. -/
def alreadySpecified (row : RewriteRule) : Bool :=
  decide (row.eraseBinderMetadata = row) &&
    (row.bindings.isSome ||
      (Match.binderFree row.left && Match.binderFree row.right &&
        row.premises.all (fun premise => (LanguageDef.Source.premisePatterns premise).all Match.binderFree)))

theorem fromCore_admitted {g : LanguageDef.Source} {r : RewriteRule} {d : Option RuleBindingSpec}
    (ok : valid g r d = true) (named : alreadySpecified r ≠ true) : fromCore r d = d := by
  have openScope : CoreReduction.closedClause r = false := by
    apply Bool.eq_false_iff.mpr
    intro closed
    apply named
    simp only [CoreReduction.closedClause,Bool.and_eq_true] at closed
    exact Bool.and_eq_true_iff.mpr ⟨closed.1.1.1,Bool.or_eq_true_iff.mpr
      (.inr (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨closed.1.1.2,closed.1.2⟩,closed.2⟩))⟩
  simp only [fromCore,outer_admitted ok,openScope]
  cases d with
  | none => simp
  | some spec =>
    change (admittedFor r spec && dependencySortsDeclared g spec) = true at ok
    simp [written_arguments (Bool.and_eq_true_iff.mp ok).1]

theorem erase_eq_of_specified {row : RewriteRule} (h : alreadySpecified row = true) :
    row.eraseBinderMetadata = row :=
  of_decide_eq_true ((Bool.and_eq_true_iff.mp h).1)

def declaration (kind : Kind) (signatures : List LogicRelationDecl) (grammar : LanguageDef.Source)
    (row : RewriteRule) : Except Failure (Option RuleBindingSpec) := do
  if alreadySpecified row then
    if valid grammar row row.bindings then return row.bindings
    else throw (.notAdmitted row.name)
  else
    let read ← namedRow kind signatures grammar row
    if !valid grammar read read.bindings then throw (.notAdmitted row.name)
    if !row.bindings.all (fun spec => read.bindings == some spec) then throw (.misdeclared row.name)
    let d := fromCore row (canonicalDeclaration read)
    if valid grammar row d then return d else throw (.notAdmitted row.name)

/-- Every failure to read a name-sensitive row reaches the caller unchanged. -/
theorem named_failure {kind : Kind} {signatures : List LogicRelationDecl} {grammar : LanguageDef.Source}
    {row : RewriteRule} {reason : Failure} (changed : alreadySpecified row ≠ true)
    (failed : namedRow kind signatures grammar row = .error reason) :
    declaration kind signatures grammar row = .error reason := by
  simp [declaration,changed,failed,bind,Except.bind]

/-- Evidence behind a reported declaration. The scope reading retains its
full row and can therefore distinguish capture from a permutation. -/
inductive Reads (kind : Kind) (signatures : List LogicRelationDecl) (grammar : LanguageDef.Source)
    (row : RewriteRule) : Option RuleBindingSpec → Prop where
  | canonical (fixed : alreadySpecified row = true) (accepted : valid grammar row row.bindings = true) :
      Reads kind signatures grammar row row.bindings
  | named (read : RewriteRule) (changed : alreadySpecified row ≠ true)
      (computed : namedRow kind signatures grammar row = .ok read)
      (coreAccepted : valid grammar read read.bindings = true)
      (agrees : row.bindings.all (fun spec => read.bindings == some spec) = true)
      (accepted : valid grammar row (fromCore row (canonicalDeclaration read)) = true) :
      Reads kind signatures grammar row (fromCore row (canonicalDeclaration read))

theorem declaration_iff {kind : Kind} {signatures : List LogicRelationDecl} {grammar : LanguageDef.Source}
    {row : RewriteRule} {d : Option RuleBindingSpec} :
    declaration kind signatures grammar row = .ok d ↔ Reads kind signatures grammar row d := by
  constructor
  · intro h
    unfold declaration at h
    split at h
    · rename_i fixed
      split at h
      · rename_i ok
        cases h
        exact .canonical fixed ok
      · cases h
    · rename_i changed
      cases read : namedRow kind signatures grammar row with
      | error e => simp [read, bind, Except.bind] at h
      | ok r =>
        simp only [read, bind, Except.bind] at h
        split at h
        · cases h
        · rename_i coreAccepted
          split at h
          · cases h
          · rename_i agrees
            split at h
            · rename_i ok
              cases h
              exact .named r changed read (by simpa using coreAccepted) (by simpa using agrees) ok
            · cases h
  · rintro (⟨fixed,accepted⟩ | ⟨r,changed,read,coreOk,agrees,accepted⟩)
    · simp [declaration,fixed,accepted,pure,Except.pure]
    · simp [declaration,changed,read,coreOk,agrees,accepted,bind,Except.bind,pure,Except.pure]

def rewrite (signatures : List LogicRelationDecl) (grammar : LanguageDef.Source) (row : RewriteRule) :
    Except Failure RewriteRule := do
  let d ← declaration .rewrite signatures grammar row
  return {row with bindings := d}

def equation (signatures : List LogicRelationDecl) (grammar : LanguageDef.Source) (row : Equation) :
    Except Failure Equation := do
  let d ← declaration .equation signatures grammar (orientedRule row .forward)
  return {row with bindings := d}

def install (signatures : List LogicRelationDecl) (language : LanguageDef.Source) : Except Failure LanguageDef.Source := do
  let grammar := canonicalGrammar language
  let rewrites ← language.rewrites.mapM (rewrite signatures grammar)
  let equations ← language.equations.mapM (equation signatures grammar)
  return {language with «rewrites» := rewrites, «equations» := equations}

/-- Syntax, order, and multiplicity of the source rows survive attachment of
the checked declarations; the program can carry its existing logic layer. -/
structure Installed (signatures : List LogicRelationDecl) (input output : LanguageDef.Source) : Prop where
  name : output.name = input.name
  types : output.types = input.types
  terms : output.terms = input.terms
  rewrites : List.Forall₂ (fun r s => ∃ d, Reads .rewrite signatures (canonicalGrammar input) r d ∧
    s = {r with bindings := d}) input.rewrites output.rewrites
  equations : List.Forall₂ (fun r s => ∃ d, Reads .equation signatures (canonicalGrammar input)
    (orientedRule r .forward) d ∧ s = {r with bindings := d}) input.equations output.equations

theorem install_sound {signatures : List LogicRelationDecl} {input output : LanguageDef.Source}
    (h : install signatures input = .ok output) : Installed signatures input output := by
  unfold install at h
  cases rs : input.rewrites.mapM (rewrite signatures (canonicalGrammar input)) with
  | error e => simp [rs,bind,Except.bind] at h
  | ok rules =>
    cases es : input.equations.mapM (equation signatures (canonicalGrammar input)) with
    | error e => simp [rs,es,bind,Except.bind] at h
    | ok eqs =>
      simp only [rs,es,bind,Except.bind,pure,Except.pure,Except.ok.injEq] at h
      subst output
      refine ⟨rfl,rfl,rfl,?_,?_⟩
      · apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ rs).imp
        intro r s hr
        cases d : declaration .rewrite signatures (canonicalGrammar input) r with
        | error e => simp [rewrite,d,bind,Except.bind] at hr
        | ok spec => exact ⟨spec,declaration_iff.mp d,by simpa [rewrite,d,bind,Except.bind,pure,Except.pure] using hr.symm⟩
      · apply (Mettapedia.Data.List.mapM_success_forall₂ _ _ _ es).imp
        intro r s hr
        cases d : declaration .equation signatures (canonicalGrammar input) (orientedRule r .forward) with
        | error e => simp [equation,d,bind,Except.bind] at hr
        | ok spec => exact ⟨spec,declaration_iff.mp d,by simpa [equation,d,bind,Except.bind,pure,Except.pure] using hr.symm⟩

private theorem fixed_map {α β : Type} {P : α → β → Prop} {update : α → β → α} {f : α → α}
    (commute : ∀ a d, f (update a d) = update (f a) d) :
    ∀ {xs ys : List α}, List.Forall₂ (fun a b => ∃ d, P a d ∧ b = update a d) xs ys →
      xs.map f = xs → ys.map f = ys
  | [], [], .nil, _ => rfl
  | a :: xs, b :: ys, .cons head tail, h => by
    obtain ⟨d,_,rfl⟩ := head
    rw [List.map_cons,List.cons.injEq] at h
    rw [List.map_cons,commute,h.1,fixed_map commute tail h.2]

theorem Installed.rows {sigs : List LogicRelationDecl} {input output : LanguageDef.Source}
    (h : Installed sigs input output) {fr : RewriteRule → RewriteRule} {fe : Equation → Equation}
    (cr : ∀ (r : RewriteRule) (d : Option RuleBindingSpec), fr {r with bindings := d} = {fr r with bindings := d})
    (ce : ∀ (e : Equation) (d : Option RuleBindingSpec), fe {e with bindings := d} = {fe e with bindings := d})
    (rs : input.rewrites.map fr = input.rewrites) (es : input.equations.map fe = input.equations) :
    output.rewrites.map fr = output.rewrites ∧ output.equations.map fe = output.equations :=
  ⟨fixed_map cr h.rewrites rs, fixed_map ce h.equations es⟩

private theorem maps_agree {α β γ : Type} {P : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ P xs ys) (f : α → γ) (g : β → γ) (eq : ∀ a b, P a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | @cons a b xs ys hab rest ih => simp [eq a b hab,ih]

theorem Installed.admissible {signatures : List LogicRelationDecl} {input output : LanguageDef.Source}
    (h : Installed signatures input output) (program : LogicExtension.LogicProgram) :
    program.AdmissibleFor output = program.AdmissibleFor input :=
  LogicExtension.LogicProgram.admissibleFor_congr program (congrArg (List.map TypeDecl.name) h.types)
    (maps_agree h.equations _ _ (by rintro r _ ⟨d,hd,rfl⟩; rfl)).symm
    (maps_agree h.rewrites _ _ (by rintro r _ ⟨d,hd,rfl⟩; rfl)).symm

end Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedBindingRead
