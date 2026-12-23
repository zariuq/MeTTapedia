module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.FormValues
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Statements

/-!
# The literal page of a table

The clauses of a table, computed from its declarations by literal forms. A definition gives the form of its
body (`definitionClause`). An axiom gives the forms of its hypotheses and of its conclusion (`axiomClause`):
the bound variables that the conclusion mentions outside a binder are the parameters, and a hypothesis is a
premise under new variables for those of its bound variables that are not parameters. A theorem gives a
sequent in the same way (`literalStatement`).

Each of them states what it is computed from: `definitionClause_states`, `axiomClause_states` and
`literalStatement_states`. `Specification.states_of_clauses` puts the clauses of a table together.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)
open Mettapedia.OSLF.Binding (Var)

/-! ## The clauses of a declaration -/

/-- The sort of an expression. -/
def sortOfExpression (signature : TermSignature) (arguments : Context) (e : Preterm) : Option Nat :=
  match infer signature arguments e with
  | some ([], s) => some s
  | _ => none

/-- The bound variables that an expression mentions outside a binder. -/
def mentioned (signature : TermSignature) (arguments : Context) (e : Preterm) : List Nat :=
  (boundPositions arguments).filter fun x => decide (x ∈ (freeVariables? signature arguments e).getD ∅)

/-- The clause of a definition. -/
def definitionClause (signature : TermSignature) (f : Nat) (body : Definition.Body) : Option (DefinitionClause signature) :=
  match known : signature f with
  | none => none
  | some d => (form signature d.arguments body.expression [] [] [] d.resultSort).map fun t => ⟨f, d, known, t⟩

/-- The premise of a hypothesis. -/
def premiseClause (signature : TermSignature) (arguments : Context) (parameters : List Nat) (h : Preterm) :
    Option (Premise signature arguments parameters) :=
  let binders := (mentioned signature arguments h).filter fun x => decide (x ∉ parameters)
  (sortOfExpression signature arguments h).bind fun s =>
    (form signature arguments h [] (sorts arguments binders ++ (sorts arguments parameters ++ []))
      (binders ++ (parameters ++ [])) s).map fun t => ⟨binders, s, t⟩

/-- The clause of an axiom. -/
def axiomClause (signature : TermSignature) (decl : TheoremDecl) : Option (AxiomClause signature) :=
  let parameters := mentioned signature decl.arguments decl.conclusion
  (sortOfExpression signature decl.arguments decl.conclusion).bind fun s =>
    (decl.hypotheses.mapM (premiseClause signature decl.arguments parameters)).bind fun ps =>
      (form signature decl.arguments decl.conclusion [] (sorts decl.arguments parameters ++ [])
        (parameters ++ []) s).map fun t => ⟨decl.arguments, parameters, ps, s, t⟩

/-- An expression of a theorem as a term of its sequent. -/
def literalTerm (signature : TermSignature) (ctx : Context) (e : Preterm) :
    Option ((s : Nat) × TableTerm signature (unknowns ctx) (sorts ctx (boundPositions ctx) ++ []) s) :=
  (sortOfExpression signature ctx e).bind fun s =>
    (form signature ctx e [] (sorts ctx (boundPositions ctx) ++ []) (boundPositions ctx ++ []) s).map fun t => ⟨s, t⟩

/-- The sequent of a theorem. -/
def literalStatement (signature : TermSignature) (ctx : Context) (hyps : List Preterm) (e : Preterm) :
    Option (Statement signature ctx) :=
  (hyps.mapM (literalTerm signature ctx)).bind fun hs =>
    (literalTerm signature ctx e).map fun t => ⟨hs, t.1, t.2⟩

/-! ## They state the declaration -/

section
variable {signature : TermSignature} {arguments : Context}

theorem typed_of_sort {e : Preterm} {s : Nat} (h : sortOfExpression signature arguments e = some s) :
    HasType signature arguments e [] s := by
  unfold sortOfExpression at h
  split at h
  · next s' found =>
    obtain rfl := Option.some.inj h
    exact infer_sound found
  · exact nomatch h

theorem mentioned_nodup (e : Preterm) : (mentioned signature arguments e).Nodup :=
  (boundPositions_nodup arguments).filter _

theorem mentioned_bound {e : Preterm} {x : Nat} (h : x ∈ mentioned signature arguments e) :
    x ∈ boundPositions arguments := (List.mem_filter.mp h).1

theorem noPosition_places (y s : Nat) (v : Var ([] : List Nat) s) (_ : formVar y s [] [] = some v) :
    noPosition s v = y := nomatch (show Var [] _ from v)

variable {defs : List (Nat × Definition.Body)}

/-- `writes_of_form` for an expression in the context of its unknowns. -/
theorem writes_of_form_here (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f) {e : Preterm} {s : Nat}
    (typed : HasType signature arguments e [] s) {Γ xs : List Nat} {w : (s : Nat) → Var Γ s → Nat}
    (places : ∀ y s v, formVar y s Γ xs = some v → w s v = y) {t : TableTerm signature (unknowns arguments) Γ s}
    (h : form signature arguments e [] Γ xs s = some t) : Writes signature defs arguments w t e :=
  writes_of_form uses (ds := []) (by rw [List.map_nil, List.append_nil]; exact typed) places h

/-- **The clause of a definition states it.** -/
theorem definitionClause_states (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f)
    (defined : Defined signature defs) {f : Nat} {body : Definition.Body} (found : defs.lookup f = some body)
    {c : DefinitionClause signature} (h : definitionClause signature f body = some c) : c.symbol = f ∧ c.States defs := by
  unfold definitionClause at h
  split at h
  · exact nomatch h
  · next d known =>
    obtain ⟨t, formed, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨d', known', typed, _⟩ := defined.body found
    obtain rfl := Option.some.inj (known.symm.trans known')
    exact ⟨rfl, body, found, writes_of_form uses (ds := body.dummies) typed noPosition_places formed,
      fun P _ within => form_uses _ [] within (fun _ h => by simp at h) _ _ _ _ formed⟩

theorem premiseClause_states (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f) {parameters : List Nat}
    (nodup : parameters.Nodup) {hypothesis : Preterm} {p : Premise signature arguments parameters}
    (h : premiseClause signature arguments parameters hypothesis = some p) : p.States defs hypothesis := by
  obtain ⟨s, sort, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, formed, rfl⟩ := Option.map_eq_some_iff.mp h
  refine ⟨?_, fun x hx => mentioned_bound (List.mem_filter.mp hx).1, typed_of_sort sort, ?_⟩
  · refine List.nodup_append.mpr ⟨(mentioned_nodup _).filter _, nodup, fun x hx y hy same => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp hx).2 (same ▸ hy)
  · exact writes_of_form_here uses (typed_of_sort sort)
      (formVar_positioned (formVar_positioned noPosition_places parameters) _) formed

/-- **The clause of an axiom states it.** -/
theorem axiomClause_states (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f) {decl : TheoremDecl}
    {c : AxiomClause signature} (h : axiomClause signature decl = some c) : c.States defs decl := by
  obtain ⟨s, sort, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ps, premises, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, formed, rfl⟩ := Option.map_eq_some_iff.mp h
  exact {
    arguments := rfl
    distinct := mentioned_nodup _
    bound := fun x hx => mentioned_bound hx
    premises := ((List.mapM_eq_some_iff_forall₂.mp premises).imp fun _ _ h =>
      premiseClause_states uses (mentioned_nodup _) h).flip
    typed := typed_of_sort sort
    writes := writes_of_form_here uses (typed_of_sort sort) (formVar_positioned noPosition_places _) formed }

theorem literalTerm_states (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f) {e : Preterm}
    {t : (s : Nat) × TableTerm signature (unknowns arguments) (sorts arguments (boundPositions arguments) ++ []) s}
    (h : literalTerm signature arguments e = some t) : HasType signature arguments e [] t.1 ∧
      Writes signature defs arguments (positioned arguments (boundPositions arguments) noPosition) t.2 e := by
  obtain ⟨s, sort, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, formed, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨typed_of_sort sort, writes_of_form_here uses (typed_of_sort sort) (formVar_positioned noPosition_places _) formed⟩

/-- **The literal sequent of a theorem states it.** -/
theorem literalStatement_states (uses : ∀ f, UsesInScope signature (symbolValue signature defs) f)
    {hyps : List Preterm} {e : Preterm} {t : Statement signature arguments}
    (h : literalStatement signature arguments hyps e = some t) : t.States defs hyps e := by
  obtain ⟨hs, hypotheses, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨u, conclusion, rfl⟩ := Option.map_eq_some_iff.mp h
  have here := literalTerm_states uses conclusion
  exact ⟨((List.mapM_eq_some_iff_forall₂.mp hypotheses).imp fun _ _ h => literalTerm_states uses h).flip, here.1, here.2⟩
end

/-! ## The page of a table -/

/-- **Clauses for all definitions and all axioms of a table state the table.** -/
theorem Specification.states_of_clauses {T : Kernel.Theory} {P : Specification T.termSignature}
    (defined : Defined T.termSignature T.definitions)
    (uses : ∀ f, UsesInScope T.termSignature (symbolValue T.termSignature T.definitions) f)
    (definitions : List.Forall₂ (fun p c => T.definitions.lookup p.1 = some p.2 ∧
      definitionClause T.termSignature p.1 p.2 = some c) T.definitions P.definitions)
    (axioms : List.Forall₂ (fun p c => T.theoremSignature p.1 = some p.2 ∧ axiomClause T.termSignature p.2 = some c)
      T.theorems P.axioms)
    (sorts : ∀ c ∈ P.axioms, ∀ x ∈ boundPositions c.arguments, x ∉ c.parameters →
      DummyAllowedVal T (sortAt c.arguments x)) : P.States T where
  definitions c mem := by
    obtain ⟨p, _, found, clause⟩ := forall₂_exists_right definitions.flip mem
    exact (definitionClause_states uses defined found clause).2
  every_definition f body found := by
    obtain ⟨c, mem, found, clause⟩ := forall₂_exists_right definitions (lookup_mem found)
    exact ⟨c, mem, (definitionClause_states uses defined found clause).1⟩
  axioms c mem := by
    obtain ⟨p, _, found, clause⟩ := forall₂_exists_right axioms.flip mem
    exact ⟨p.1, p.2, found, axiomClause_states uses clause⟩
  every_axiom index decl found := by
    obtain ⟨c, mem, _, clause⟩ := forall₂_exists_right axioms (lookup_mem found)
    exact ⟨c, mem, axiomClause_states uses clause⟩
  sorts := sorts

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
