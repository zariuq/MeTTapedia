module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Purification
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Provability

/-!
# The clauses of a specification on its page

A page states a definition and an axiom by terms over unknowns. An unknown stands for a regular variable of the
declaration and takes the bound variables on which it may depend as arguments. This file says which clauses
state a given table.

* `Writes`: a term over the unknowns says what an expression of MM0 says. The two have the same value,
  whatever stands for the unknowns. So the choice of names for bound variables does not matter.
* `DefinitionClause`: the right side of a definition, a term without variables.
* `AxiomClause`: premises and a conclusion. A premise holds under new variables, its `binders`. The bound
  variables that the conclusion mentions outside a binder are the `parameters`: they stand for variables of
  the page, different ones for different parameters.
* `Specification`: a list of definitions and a list of axioms. `Specification.States` says that they are the
  definitions and the axioms of the table.

`Specification.Added` lists the instances of these clauses at terms of a page, together with the inference for
dummy variables. What is supplied for an unknown must not mention the variable that stands for a parameter: if the
regular variable depends on the parameter, the clause gives it as an argument. This is MM0's condition on
disjoint variables. For the variables that a clause binds it holds without being stated.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0 (Kernel.Theory)
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.Languages.MM0.GSLTCompleteness (DummyAllowedVal)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (equation Instances)

/-! ## Terms that say what an expression says -/

/-- The unknowns of a declaration: its regular variables, each with the sorts of the bound variables on which it
may depend. -/
abbrev unknowns (arguments : Context) : Fin (regularPositions arguments).length → List Nat × Nat :=
  nameArity arguments (regularPositions arguments)

/-- The sorts of a list of variables. -/
abbrev sorts (arguments : Context) (xs : List Nat) : List Nat := xs.map (sortAt arguments)

/-- Values for new variables, which stand in front, and for the old ones. -/
def front {Srt α : Type} {Γ : List Srt} : (bs : List Srt) → (Nat → α) → ((s : Srt) → Var Γ s → α) →
    (s : Srt) → Var (bs ++ Γ) s → α
  | [], _, w => w
  | _ :: _, zs, w => fun _ v => match v with
    | .zero => zs 0
    | .succ v => front _ (fun i => zs (i + 1)) w _ v

/-- The variables `xs` in front of others, each with its position. -/
abbrev positioned (arguments : Context) (xs : List Nat) {Γ : List Nat} (w : (s : Nat) → Var Γ s → Nat) :
    (s : Nat) → Var (sorts arguments xs ++ Γ) s → Nat := front (sorts arguments xs) (fun j => xs.getD j 0) w

/-- No variables. -/
abbrev noPosition : (s : Nat) → Var ([] : List Nat) s → Nat := fun _ v => nomatch v

/-- A map from no variables. -/
abbrev noVariables {A B : Type} {f : A → B} {Δ : List B} : VarMap f [] Δ := fun _ v => nomatch v

/-- **A term over the unknowns of a declaration says what an expression says**: whatever stands for the unknowns
and the variables, the two have the same value. The variable `v` of the term stands for the bound variable at
position `w v`. -/
def Writes (signature : TermSignature) (defs : List (Nat × Definition.Body)) (arguments : Context)
    {Γ : List Nat} (w : (s : Nat) → Var Γ s → Nat) {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s)
    (e : Preterm) : Prop :=
  ∀ (names : Names (Fin (regularPositions arguments).length)) (L : Stack),
    eval (symbolValue signature defs) (reading arguments (regularPositions arguments) names) e [] L =
      value (withNames (tableAlgebra (symbolValue signature defs)) names) t fun s v => lookup (w s v) L

section
variable {signature : TermSignature} {W : Type} {e : W → List Nat × Nat}

mutual
/-- The terms of the table that occur in a term have a property. -/
def UsesOnly (P : Nat → Prop) : {Γ : List Nat} → {s : Nat} → TableTerm signature e Γ s → Prop
  | _, _, .var _ => True
  | _, _, .op (.inl o) xs => P o.symbol ∧ ArgumentsUseOnly P xs
  | _, _, .op (.inr _) xs => ArgumentsUseOnly P xs

def ArgumentsUseOnly (P : Nat → Prop) : {as : List (List Nat × Nat)} → {Γ : List Nat} →
    Args (ContextualFamily.signature (tableSignature signature) e) as Γ → Prop
  | _, _, .nil => True
  | _, _, .cons x xs => UsesOnly P x ∧ ArgumentsUseOnly P xs
end
end

/-! ## The clauses -/

/-- A definition `f … == right`. -/
structure DefinitionClause (signature : TermSignature) where
  symbol : Nat
  declaration : TermDecl
  known : signature symbol = some declaration
  right : TableTerm signature (unknowns declaration.arguments) [] declaration.resultSort

/-- **The clause states the definition of its symbol.** Its right side uses no further definitions than the body
does. -/
def DefinitionClause.States {signature : TermSignature} (defs : List (Nat × Definition.Body))
    (c : DefinitionClause signature) : Prop :=
  ∃ body, defs.lookup c.symbol = some body ∧
    Writes signature defs c.declaration.arguments noPosition c.right body.expression ∧
    ∀ P : Nat → Prop, (∀ g, defs.lookup g = none → P g) → SymbolsWithin P body.expression → UsesOnly P c.right

/-- A premise under new variables. -/
structure Premise (signature : TermSignature) (arguments : Context) (parameters : List Nat) where
  binders : List Nat
  sort : Nat
  statement : TableTerm signature (unknowns arguments) (sorts arguments binders ++ (sorts arguments parameters ++ [])) sort

/-- An axiom: its variables, its parameters, its premises and its conclusion. -/
structure AxiomClause (signature : TermSignature) where
  arguments : Context
  parameters : List Nat
  premises : List (Premise signature arguments parameters)
  sort : Nat
  conclusion : TableTerm signature (unknowns arguments) (sorts arguments parameters ++ []) sort

/-- The premise states a hypothesis of the axiom. -/
structure Premise.States {signature : TermSignature} (defs : List (Nat × Definition.Body)) {arguments : Context}
    {parameters : List Nat} (p : Premise signature arguments parameters) (hypothesis : Preterm) : Prop where
  distinct : (p.binders ++ parameters).Nodup
  bound : ∀ x ∈ p.binders, x ∈ boundPositions arguments
  typed : HasType signature arguments hypothesis [] p.sort
  writes : Writes signature defs arguments (positioned arguments p.binders (positioned arguments parameters noPosition))
    p.statement hypothesis

/-- **The clause states the axiom.** -/
structure AxiomClause.States {signature : TermSignature} (defs : List (Nat × Definition.Body))
    (c : AxiomClause signature) (decl : TheoremDecl) : Prop where
  arguments : c.arguments = decl.arguments
  distinct : c.parameters.Nodup
  bound : ∀ x ∈ c.parameters, x ∈ boundPositions c.arguments
  premises : List.Forall₂ (fun p h => p.States defs h) c.premises decl.hypotheses
  typed : HasType signature c.arguments decl.conclusion [] c.sort
  writes : Writes signature defs c.arguments (positioned c.arguments c.parameters noPosition) c.conclusion decl.conclusion

/-- The definitions and axioms of a page. -/
structure Specification (signature : TermSignature) where
  definitions : List (DefinitionClause signature)
  axioms : List (AxiomClause signature)

/-- **The page states the table**: its clauses are the definitions and the axioms of the table. The bound variables
of an axiom that are not parameters must have sorts that MM0 allows for dummy variables. -/
structure Specification.States (T : Kernel.Theory) (P : Specification T.termSignature) : Prop where
  definitions : ∀ c ∈ P.definitions, c.States T.definitions
  every_definition : ∀ f body, T.definitions.lookup f = some body → ∃ c ∈ P.definitions, c.symbol = f
  axioms : ∀ c ∈ P.axioms, ∃ index decl, T.theoremSignature index = some decl ∧ c.States T.definitions decl
  every_axiom : ∀ index decl, T.theoremSignature index = some decl → ∃ c ∈ P.axioms, c.States T.definitions decl
  sorts : ∀ c ∈ P.axioms, ∀ x ∈ boundPositions c.arguments, x ∉ c.parameters →
    DummyAllowedVal T (sortAt c.arguments x)

/-! ## Their instances on a page -/

section
variable {H : Sorts} {V : Type} {signature : TermSignature} {cs : List (Scheme H Constructor)}
  (L : Layout signature cs V) {B : Frame (Constructor.signature (Terms cs) V)} {Ω Ω' : List (Ty H V)}

/-- What is supplied for the unknowns of a declaration: a term of the page for each, over the variables on which it
may depend and the variables of the context. -/
abbrev Supply (arguments : Context) (B : Frame (Constructor.signature (Terms cs) V)) (Ω : List (Ty H V)) :=
  OpenAssignment (S := Constructor.signature (Terms cs) V) (L.names (unknowns arguments)).arity B.arity Ω

/-- **A clause's term with what is supplied for its unknowns**, in a longer context. -/
def Layout.fill {arguments : Context} (θ : Supply L arguments B Ω) (ρ : (a : Ty H V) → Var Ω a → Var Ω' a)
    {Γ : List Nat} (κ : VarMap L.map.sortMap Γ Ω') {s : Nat} (t : TableTerm signature (unknowns arguments) Γ s) :
    Tm B Ω' (L.srt s) :=
  OpenAssignment.act θ (fun _ v => .var (ρ _ v)) (fun _ v => .var v) (L.embed κ t)

/-- The arguments of an operation, from what is supplied for its regular variables. -/
def Layout.arguments (arguments : Context) : (us : List Nat) →
    ((i : Fin us.length) → Tm B ((nameArity arguments us i).1.map L.map.sortMap ++ Ω) (L.srt (nameArity arguments us i).2)) →
      Args (ParametricSource.ParameterTerms (Terms cs) B)
        (mapArities L.map.sortMap (us.map (argumentArity arguments))) Ω
  | [], _ => .nil
  | _ :: us, θ => .cons (θ ⟨0, by simp⟩) (Layout.arguments arguments us fun i => θ i.succ)

/-- **An operation of the table, applied** to what is supplied for its regular variables. -/
def Layout.applied {s : Nat} (o : Operation signature s) (θ : Supply L o.declaration.arguments B Ω) :
    Tm B Ω (L.srt s) :=
  .op (.inl (L.map.opMap o)) (castArgsArity (T := ParametricSource.ParameterTerms (Terms cs) B)
    (L.map.carriesArity o).symm (L.arguments o.declaration.arguments _ θ))

/-- The hypotheses below new variables. -/
abbrev weakened (bs : List (Ty H V)) (hs : Facts Judged B Ω) : Facts Judged B (bs ++ Ω) :=
  hs.map fun j => j.weaken bs

/-- **What is supplied for an unknown does not mention the variable of a parameter**: a regular variable that depends on
the parameter takes it as an argument, and one that does not depend on it must not mention it. Different parameters are
different variables. -/
structure Disjoint {arguments : Context} {parameters : List Nat} (θ : Supply L arguments B Ω)
    (κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω) : Prop where
  different : ∀ {s s' : Nat} (v : Var (sorts arguments parameters ++ []) s)
    (v' : Var (sorts arguments parameters ++ []) s'), sameVar (S := Constructor.signature (Terms cs) V) (κ s v) (κ s' v') =
      sameVar (S := tableSignature signature) v v'
  absent : ∀ (i : Fin (regularPositions arguments).length) {s : Nat} (v : Var (sorts arguments parameters ++ []) s),
    countVar (weakenVar (S := ParametricSource.ParameterTerms (Terms cs) B) _ (κ s v)) (θ i) = 0

/-- The sequent of a premise. -/
def Premise.sequent {arguments : Context} {parameters : List Nat} (p : Premise signature arguments parameters)
    (hs : Facts Judged B Ω) (θ : Supply L arguments B Ω)
    (κ : VarMap L.map.sortMap (sorts arguments parameters ++ []) Ω) : Query Judged B :=
  ⟨(sorts arguments p.binders).map L.map.sortMap ++ Ω, weakened _ hs, theoremOf (L.fill θ
    (fun _ v => weakenVar (S := Constructor.signature (Terms cs) V) _ v)
    (liftVarMap L.map.sortMap κ (sorts arguments p.binders)) p.statement)⟩
end

/-- **The inferences that a specification adds to the core**: its definitions, its axioms, and that a dummy variable
can be left out. -/
inductive Specification.Added {H : Sorts} {V : Type} {T : Kernel.Theory} {cs : List (Scheme H Constructor)}
    (P : Specification T.termSignature) (L : Layout T.termSignature cs V)
    (B : Frame (Constructor.signature (Terms cs) V)) : Instances Judged B
  | definition {c : DefinitionClause T.termSignature} (mem : c ∈ P.definitions) {Ω : List (Ty H V)}
      (hs : Facts Judged B Ω) (θ : Supply L c.declaration.arguments B Ω) :
      Specification.Added P L B [] ⟨Ω, hs, equation (js := coreJudgments)
        (L.applied ⟨c.symbol, c.declaration, c.known, rfl⟩ θ)
        (L.fill θ (fun _ v => v) noVariables c.right)⟩
  | «axiom» {c : AxiomClause T.termSignature} (mem : c ∈ P.axioms) {Ω : List (Ty H V)} (hs : Facts Judged B Ω)
      (θ : Supply L c.arguments B Ω) (κ : VarMap L.map.sortMap (sorts c.arguments c.parameters ++ []) Ω)
      (disjoint : Disjoint L θ κ) :
      Specification.Added P L B (c.premises.map fun p => p.sequent L hs θ κ)
        ⟨Ω, hs, theoremOf (L.fill θ (fun _ v => v) κ c.conclusion)⟩
  | dummy {s : Nat} (allowed : DummyAllowedVal T s) {Ω : List (Ty H V)} (hs : Facts Judged B Ω) {a : Ty H V}
      (p : Tm B Ω a) :
      Specification.Added P L B
        [⟨[L.srt s] ++ Ω, weakened [L.srt s] hs, theoremOf (rename (S := ParametricSource.ParameterTerms (Terms cs) B)
          (fun _ v => weakenVar (S := ParametricSource.ParameterTerms (Terms cs) B) [L.srt s] v) p)⟩]
        ⟨Ω, hs, theoremOf p⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
