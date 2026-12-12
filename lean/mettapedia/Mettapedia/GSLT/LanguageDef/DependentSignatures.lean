module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.InductiveSyntax
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveTelescopeSpine

/-!
# Dependent signatures for authored families and operations

A family head binds its parameters followed by its indices. A constructor
binds the same parameters followed by its own fields. Its declared result
determines its output indices. An operation can supply a telescope and
result in this same notation. Resolution checks scope and translates
dependent products into the existing locally scoped dependent syntax.
Formation of the resulting types belongs to the selected universe and
computation rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures

open ModuleSource.InductiveSyntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {Head : Type} {n m : Nat}

abbrev Scope (Head : Type) (n : Nat) := String → Option (Tm Head n)

/-- An interpreted projection is a unary operation on the supplied record. -/
abbrev Projections (Head : Type) := String → Nat → Option (Tm Head 0)

def bind (scope : Scope Head n) (binder : String) : Scope Head (n + 1) :=
  fun x => if x = binder then some (.var 0) else (scope x).map (rename wk)

def read (projections : Projections Head) {n : Nat} (scope : Scope Head n) (term : Term) : Option (Tm Head n) :=
  match term with
  | .name x => scope x
  | .app f a => return .app (← read projections scope f) (← read projections scope a)
  | .arrow a b => return .pi (← read projections scope a) (rename wk (← read projections scope b))
  | .pi x a b => return .pi (← read projections scope a) (← read projections (bind scope x) b)
  | .project owner field value => do
    let f ← projections owner field
    return .app (liftClosed f) (← read projections scope value)
termination_by structural term

def mapScope (σ : Sub Head n m) (scope : Scope Head n) : Scope Head m :=
  fun x => (scope x).map (subst σ)

theorem bind_map (σ : Sub Head n m) (scope : Scope Head n) (x : String) :
    bind (mapScope σ scope) x = mapScope (liftSub σ) (bind scope x) := by
  funext y
  by_cases h : y = x
  · simp [bind, mapScope, h, subst, liftSub]
  · cases e : scope y <;> simp [bind, mapScope, h, e]

/-- Elaborating a dependent sort commutes with arbitrary simultaneous
substitution, including beneath an authored dependent product. -/
theorem read_substitute (projections : Projections Head) (term : Term) (σ : Sub Head n m)
    (scope : Scope Head n) :
    read projections (mapScope σ scope) term = (read projections scope term).map (subst σ) := by
  induction term generalizing n m with
  | name => rfl
  | app f a ihf iha =>
    simp only [read, ihf σ scope, iha σ scope]
    cases read projections scope f <;> cases read projections scope a <;> rfl
  | arrow a b iha ihb =>
    simp only [read, iha σ scope, ihb σ scope]
    cases read projections scope a <;> cases read projections scope b <;> simp [subst]
  | pi x a b iha ihb =>
    simp only [read, bind_map, iha σ scope, ihb (liftSub σ) (bind scope x)]
    cases read projections scope a <;> cases read projections (bind scope x) b <;> rfl
  | project owner field value ih =>
    simp only [read, ih σ scope]
    cases projections owner field <;> cases read projections scope value <;> simp [subst]

structure Declaration where
  name : String
  arguments : List Binder
  result : Term
  deriving Repr, DecidableEq

/-- Family indices bind only in the family sort. For example `Cons` binds
its own length `n` and returns `Vec A (Succ n)`. -/
def declarations (family : Family) : List Declaration :=
  ⟨family.name, family.parameters ++ family.indices, family.sort⟩ ::
    family.constructors.map fun c => ⟨c.name, family.parameters ++ c.fields, c.result⟩

structure Profile (Head : Type) where
  arity : Nat
  arguments : Ctx Head arity
  result : Tm Head arity

def Profile.type (p : Profile Head) : Tm Head 0 :=
  TelescopeAbstraction.closeType p.arguments p.result

/-- Previously declared fields enter the scope before later argument types
are read. Newly bound variables have de Bruijn index zero. -/
def telescope (projections : Projections Head) {n : Nat} (scope : Scope Head n) (context : Ctx Head n)
    (args : List Binder) (result : Term) : Option (Profile Head) :=
  match args with
  | [] => return ⟨n, context, ← read projections scope result⟩
  | b :: rest => do
    let type ← read projections scope b.type
    telescope projections (bind scope b.name) (.snoc context type) rest result
termination_by structural args

def familyScope (globals : Scope Head 0) (names : List String) (qualify : String → Lean.Name) : Scope Head 0 :=
  fun x => if x ∈ names then some (.const (qualify x)) else globals x

/-- Resolve a simultaneous declaration group. External symbols include
the chosen universe and imported constructors. An operation supplement
explicitly supplies the type of each declared operation. -/
def elaborate (globals : Scope Head 0) (projections : Projections Head)
    (families : List Family) (operations : List Declaration) (qualify : String → Lean.Name := Lean.Name.mkSimple) :
    Option (List (String × Profile Head)) := do
  let group := families.flatMap declarations ++ operations
  let names := group.map Declaration.name
  guard (names.map qualify).Nodup
  guard (names.all fun x => (globals x).isNone)
  group.mapM fun d => do
    let p ← telescope projections (familyScope globals names qualify) .nil d.arguments d.result
    return (d.name, p)

def Profile.apply (p : Profile Head) (f : Tm Head n) (σ : Sub Head p.arity n) : Tm Head n :=
  TelescopeAbstraction.applyClosed p.arguments σ f

/-- Checking the arguments in their dependent order produces the
instantiated result type, even for function-valued fields. -/
theorem Profile.application {R : Rules Head} {Γ : Ctx Head n} (p : Profile Head)
    (σ : Sub Head p.arity n) {f : Tm Head n}
    (headTyped : FormationSensitive.DeclarationSpine R Γ f (liftClosed p.type))
    (fields : FormationSensitive.CtxMor R p.arguments Γ σ) :
    FormationSensitive.DeclarationSpine R Γ (p.apply f σ) (subst σ p.result) :=
  FormationSensitive.DeclarationSpine.applyTelescope _ _ _ headTyped fields

/-- Typing either side of a rule once under its declaration telescope
covers all typed instances. The target may have a convertible principal
sort, independently established in the rule telescope. -/
theorem rule_instance {R : Rules Head} {Γ : Ctx Head n} {Δ : Ctx Head m}
    {left right sourceType targetType : Tm Head n} {u : Head}
    (lhs : FormationSensitive.Judgment R Γ left sourceType)
    (rhs : FormationSensitive.Judgment R Γ right targetType)
    (formed : FormationSensitive.Typing R Γ sourceType (.head u)) (universeHead : R.isUniverse u)
    (converts : Conv R.headEq targetType sourceType R.computation)
    {σ : Sub Head n m} (context : FormationSensitive.ContextFormation R Δ)
    (fields : FormationSensitive.CtxMor R Γ Δ σ) :
    FormationSensitive.Judgment R Δ (subst σ left) (subst σ sourceType) ∧
      FormationSensitive.Judgment R Δ (subst σ right) (subst σ sourceType) := by
  refine ⟨lhs.substitute context fields, ?_⟩
  exact (FormationSensitive.Judgment.mk rhs.context (.conv rhs.typing formed universeHead converts)).substitute
    context fields

end Mettapedia.GSLT.LanguageDef.DependentSignatures
