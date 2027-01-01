module

public import Mettapedia.GSLT.Compilation.Correctness.SchemaReadings
public import Mettapedia.GSLT.Compilation.Correctness.TypedOccurrences

/-!
# Typed sites supplied by source typing

Each rule retains all its possible sort assignments. Each term of
a selected formation has a type derivation and any of its intrinsic
readings. A selector may forget the reading or reconstruct one at every
address. Both operations preserve the rule position, ordered premises,
the local contexts of calls and the element scope of every quantifier.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchemaSites

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open EquationSemantics (BinderScope)
open SortedRewriting
open SchemaReadings (Choice FormsAt assigned Position)
open TypedOccurrences (Formation Sites Demand CallForm nested compatible)

universe u v
variable {l : LanguageDef.Source} {relations : List LogicRelationDecl} {W : Evidence.{u}} {V : Evidence.{v}}
  {D : BinderScope} {c : Convention} {δ : Declarations} {Γ Δ Θ : List TypeExpr}
  {i q : Nat} {p : Premise}

theorem joined_iff (Γ Δ Θ : List TypeExpr) :
    Joined Γ Δ Θ ↔ compatible Γ Δ Δ.length ∧ Θ = nested Γ Δ := by
  constructor
  · intro j
    rcases j with ⟨suffix,rfl⟩ | ⟨suffix,rfl⟩
    · exact ⟨⟨rfl,.inl suffix⟩,by simp [nested,suffix.length_le]⟩
    · refine ⟨⟨rfl,.inr suffix⟩,?_⟩
      unfold nested
      split
      · exact (suffix.eq_of_length_le ‹_›).symm
      · rfl
  · rintro ⟨h,rfl⟩
    rcases h.2 with suffix | suffix
    · exact .inl ⟨suffix,by simp [nested,suffix.length_le]⟩
    · refine .inr ⟨suffix,?_⟩
      unfold nested
      split
      · exact suffix.eq_of_length_le ‹_›
      · rfl

/-- Extract the execution shape from the choices at the term sites. -/
def demand :
    {D : BinderScope} → {c : Convention} → {δ : Declarations} →
      {Γ : List TypeExpr} → {q : Nat} → {p : Premise} →
      Condition W relations i D c δ Γ q p → Demand
  | _,_,_,_,_,_,.call (Δ := scope) (a := a) (b := b) _ _ _ => .call scope a b
  | _,_,_,Γ,_,_,.localStep (step := step) _ _ =>
      .call (step.binders ++ Γ) step.resultType step.resultType
  | _,_,_,_,_,_,.relation (ts := ts) _ _ => .relation ts
  | _,_,_,_,_,_,.fresh _ _ => .fresh
  | D,_,_,_,_,_,.each (xs := xs) (a := a) _ _ body => .each (D xs) a (demand body)

def demands :
    {i : Nat} → {ps : List Premise} →
      Conditions W relations D c δ i ps → List Demand
  | _,_,.nil => []
  | _,_,.cons p ps => demand p :: demands ps

theorem call_form {a b} (h : Condition W relations i D c δ Γ q p)
    (call : demand h = .call Δ a b) : CallForm Γ p Δ a b := by
  cases h <;> simp only [demand,Demand.call.injEq,reduceCtorEq] at call
  · obtain ⟨rfl,rfl,rfl⟩ := call
    exact .ordinary _ _ _ _ _ ‹_›
  · obtain ⟨rfl,rfl,rfl⟩ := call
    exact .localStep _

theorem demand_map (go : Convert W V) :
    ∀ {D c δ Γ q p} (h : Condition W relations i D c δ Γ q p),
      demand (h.map go) = demand h
  | _,_,_,_,_,_,.call .. => rfl
  | _,_,_,_,_,_,.localStep .. => rfl
  | _,_,_,_,_,_,.relation .. => rfl
  | _,_,_,_,_,_,.fresh .. => rfl
  | _,_,_,_,_,_,.each _ _ child => by rw [Condition.map,demand,demand,demand_map go child]

theorem demands_map (go : Convert W V) :
    ∀ {i ps} (xs : Conditions W relations D c δ i ps), demands (xs.map go) = demands xs
  | _,_,.nil => rfl
  | _,_,.cons x xs => by rw [Conditions.map,demands,demands,demand_map,demands_map go xs]

theorem demand_count :
    ∀ {i ps} (xs : Conditions W relations D c δ i ps), (demands xs).length = ps.length
  | _,_,.nil => rfl
  | _,_,.cons _ xs => congrArg Nat.succ (demand_count xs)

def formation (x : Choice l relations W) : Formation where
  input := x.input
  output := x.output
  locals := (instanceContext (assigned (l.rewrites.get x.position) x.extra)).map
    fun (name,ty) => (name,x.scope name,ty)
  premises := demands x.schema.premises

theorem formation_map (go : Convert W V) (x : Choice l relations W) :
    formation (x.map go) = formation x := by
  unfold formation Choice.map Schema.map
  simp only [demands_map]

theorem premise_count (x : Choice l relations W) :
    (formation x).premises.length = (l.rewrites.get x.position).premises.length :=
  demand_count x.schema.premises

/-- This type contains every intrinsic realization of each typed
position. In particular alias choice is local to the term. -/
structure Realization (l : LanguageDef.Source) (c : Convention) (δ : Declarations) (Γ : List TypeExpr)
    (site : RulePatternSite) (p : Pattern) (s : TypeExpr) where
  typing : Typed l c δ Γ site p s
  reading : Reading l c δ Γ site p s

noncomputable def realize : Convert (Typed l) (Realization l) :=
  fun proof => ⟨proof,chooseReading proof⟩

theorem forget : Convert (Realization l) (Typed l) := fun x => x.typing

def body : Convert (Realization l) (Reading l) := fun x => x.reading

def source (l : LanguageDef.Source) (relations : List LogicRelationDecl) : Sites l where
  Site := Choice l relations (Typed l)
  index := Choice.position
  formation := formation

def intrinsic (l : LanguageDef.Source) (relations : List LogicRelationDecl) : Sites l where
  Site := Choice l relations (Realization l)
  index := Choice.position
  formation := formation

theorem intrinsic_order (x : (intrinsic l relations).Site) :
    (x.map body).schema.locations.map Occurrence.observation =
      records ((intrinsic l relations).rule x) :=
  SchemaReadings.order (x.map body)

theorem intrinsic_left (x : (intrinsic l relations).Site) (name : String) :
    (uses x.schema.left.reading.body).contains name =
      ((intrinsic l relations).rule x).left.freeFvarNames.contains name :=
  SchemaReadings.read_left (x.map body) name

theorem realizes (x : (source l relations).Site) :
    ∃ y : (intrinsic l relations).Site,
      (intrinsic l relations).index y = (source l relations).index x ∧
      (intrinsic l relations).formation y = (source l relations).formation x ∧
      (y.map body).schema.locations.map Occurrence.observation = records ((source l relations).rule x) :=
  ⟨x.map realize,rfl,formation_map _ _,intrinsic_order (x.map realize)⟩

theorem covered_iff :
    Function.Surjective (intrinsic l relations).index ↔ SchemaReadings.WellFormed l relations := by
  rw [SchemaReadings.source_iff]
  constructor
  · intro full n
    obtain ⟨x,rfl⟩ := full n
    exact ⟨x.map forget,rfl⟩
  · intro full n
    obtain ⟨x,rfl⟩ := full n
    exact ⟨x.map realize,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.SchemaSites

#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.covered_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.realizes
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaSites.intrinsic_order
