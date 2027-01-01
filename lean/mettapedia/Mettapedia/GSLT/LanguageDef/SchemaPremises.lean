module

public import Mettapedia.GSLT.LanguageDef.SchemaFormation

/-!
# Reading a typed premise at its original address

A premise keeps its position, quantifier depth and the argument number
of each of its terms. The scope of a collection and the scope of its
quantifier must be compatible. Their common extension is used inside
the body, with premise-local binders prepended at a local step.

Both the source typing and the intrinsic presentation use this
structure. Reconstruction replaces the evidence at each term while
preserving the whole premise tree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.MeTTaIL.Syntax
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)
open SortedRewriting

/-- Two active scopes have to agree on their shared outer binders.
The body sees the longer of the two, innermost binder first. -/
def Joined (ambient capture body : List TypeExpr) : Prop :=
  (ambient <:+ capture ∧ body = capture) ∨ (capture <:+ ambient ∧ body = ambient)

theorem Joined.length {Γ Δ Θ : List TypeExpr} (join : Joined Γ Δ Θ) :
    Θ.length = max Γ.length Δ.length := by
  rcases join with ⟨suffix,rfl⟩ | ⟨suffix,rfl⟩
  · exact (max_eq_right suffix.length_le).symm
  · exact (max_eq_left suffix.length_le).symm

theorem Joined.root (Δ : List TypeExpr) : Joined [] Δ Δ :=
  .inl ⟨⟨Δ,List.append_nil _⟩,rfl⟩

theorem Joined.determined {Γ Δ Θ Υ : List TypeExpr} (a : Joined Γ Δ Θ) (b : Joined Γ Δ Υ) :
    Θ = Υ := by
  have h := a.length.trans b.length.symm
  rcases a with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rcases b with ⟨s,rfl⟩ | ⟨s,rfl⟩
  · rfl
  · exact s.eq_of_length h
  · exact s.eq_of_length h
  · rfl

universe u v

abbrev Evidence := Convention → Declarations → List TypeExpr → RulePatternSite → Pattern → TypeExpr → Sort u

/-- Each relation argument has its own address. -/
inductive Fields (W : Evidence.{u}) (c : Convention) (δ : Declarations) (Γ : List TypeExpr)
    (i q : Nat) : Nat → List Pattern → List TypeExpr → Sort (max 1 u) where
  | nil {j : Nat} : Fields W c δ Γ i q j [] []
  | cons {j : Nat} {x : Pattern} {xs : List Pattern} {t : TypeExpr} {ts : List TypeExpr}
      (head : W c δ Γ (.premise i q j) x t) (tail : Fields W c δ Γ i q (j+1) xs ts) :
      Fields W c δ Γ i q j (x :: xs) (t :: ts)

/-- A declaration of one premise. The input and result of an ordinary
step can have distinct sorts. A locally scoped step uses its written
telescope and common endpoint sort. -/
inductive Condition (W : Evidence.{u}) (relations : List LogicRelationDecl) (i : Nat) :
    BinderScope → Convention → Declarations → List TypeExpr → Nat → Premise → Sort (max 1 u) where
  | call {D : BinderScope} {c : Convention} {δ : Declarations} {Γ Δ : List TypeExpr}
      {q : Nat} {s t : Pattern} {a b : TypeExpr} (extension : Γ <:+ Δ)
      (source : W c δ Δ (.premise i q 0) s a)
      (target : W c δ Δ (.premise i q 1) t b) :
      Condition W relations i D c δ Γ q (.congruence s t)
  | localStep {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
      {q : Nat} {step : ScopedStepPremise}
      (source : W c δ (step.binders ++ Γ) (.premise i q 0) step.source step.resultType)
      (target : W c δ (step.binders ++ Γ) (.premise i q 1) step.target step.resultType) :
      Condition W relations i D c δ Γ q (.scopedStep step)
  | relation {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
      {q : Nat} {name : String} {xs : List Pattern} {ts : List TypeExpr}
      (signature : relationArgTypes? relations name xs.length = some ts)
      (fields : Fields W c δ Γ i q 0 xs ts) :
      Condition W relations i D c δ Γ q (.relationQuery name xs)
  | fresh {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr}
      {q : Nat} {guard : FreshnessCondition} {a t : TypeExpr}
      (name : FreeTypeContext.ofList δ guard.varName = some a)
      (subject : W c δ Γ (.premise i q 0) guard.term t) :
      Condition W relations i D c δ Γ q (.freshness guard)
  | each {D : BinderScope} {c : Convention} {δ : Declarations} {Γ Δ : List TypeExpr}
      {q : Nat} {xs x : String} {p : Premise} {k : CollType} {a : TypeExpr}
      (collection : FreeTypeContext.ofList δ xs = some (.collection k a))
      (bound : Joined Γ (D xs) Δ)
      (body : Condition W relations i (shadow D x (D xs)) (c.under x (D xs))
        ((x,a) :: δ) Δ (q+1) p) :
      Condition W relations i D c δ Γ q (.forAll xs x p)

/-- Index the list from its actual position in the rule. -/
inductive Conditions (W : Evidence.{u}) (relations : List LogicRelationDecl) (D : BinderScope)
    (c : Convention) (δ : Declarations) : Nat → List Premise → Sort (max 1 u) where
  | nil {i} : Conditions W relations D c δ i []
  | cons {i : Nat} {p : Premise} {ps : List Premise}
      (head : Condition W relations i D c δ [] 0 p)
      (tail : Conditions W relations D c δ (i+1) ps) :
      Conditions W relations D c δ i (p :: ps)

abbrev Convert (W : Evidence.{u}) (V : Evidence.{v}) :=
  ∀ {c δ Γ site p s}, W c δ Γ site p s → V c δ Γ site p s

variable {W : Evidence.{u}} {V : Evidence.{v}} {relations : List LogicRelationDecl}
  {D : BinderScope} {c : Convention} {δ : Declarations} {Γ : List TypeExpr} {i q : Nat}

def Fields.map (go : Convert W V) :
    {j : Nat} → {xs : List Pattern} → {ts : List TypeExpr} →
      Fields W c δ Γ i q j xs ts → Fields V c δ Γ i q j xs ts
  | _,_,_,.nil => .nil
  | _,_,_,.cons a as => .cons (go a) (as.map go)

def Condition.map (go : Convert W V) :
    {D : BinderScope} → {c : Convention} → {δ : Declarations} →
      {Γ : List TypeExpr} → {q : Nat} → {p : Premise} →
      Condition W relations i D c δ Γ q p → Condition V relations i D c δ Γ q p
  | _,_,_,_,_,_,.call ext s t => .call ext (go s) (go t)
  | _,_,_,_,_,_,.localStep s t => .localStep (go s) (go t)
  | _,_,_,_,_,_,.relation h fs => .relation h (fs.map go)
  | _,_,_,_,_,_,.fresh h subject => .fresh h (go subject)
  | _,_,_,_,_,_,.each h scope p => .each h scope (p.map go)

def Conditions.map (go : Convert W V) :
    {i : Nat} → {ps : List Premise} →
      Conditions W relations D c δ i ps → Conditions V relations D c δ i ps
  | _,_,.nil => .nil
  | _,_,.cons p ps => .cons (p.map go) (ps.map go)

variable {l : LanguageDef.Source} {r : RewriteRule} {a b : TypeExpr}

/-- A witness exists for every typing. All possible witnesses are
retained as the type of readings at that site. -/
noncomputable def chooseReading : Convert (Typed l) (Reading l) :=
  fun proof => Classical.choice proof.reads

structure Schema (W : Evidence.{u}) (relations : List LogicRelationDecl) (r : RewriteRule)
    (D : BinderScope) (a b : TypeExpr) : Sort (max 1 u) where
  left : W (convention r D) (instanceContext r) [] .left r.left a
  right : W (convention r D) (instanceContext r) [] .right r.right b
  premises : Conditions W relations D (convention r D) (premiseContext r) 0 r.premises

def Schema.map (go : Convert W V) (x : Schema W relations r D a b) :
    Schema V relations r D a b := ⟨go x.left,go x.right,x.premises.map go⟩

theorem schema_of_typing (sides : Sides l r D a b)
    (hyp : Conditions (Typed l) relations D (convention r D) (premiseContext r) 0 r.premises) :
    Nonempty (Schema (Reading l) relations r D a b) :=
  ⟨Schema.map chooseReading ⟨sides.left,sides.right,hyp⟩⟩

/-- The order and multiplicity of the matched variables follows from
readback, independently of any choice made during reconstruction. -/
theorem Schema.leftReads (s : Schema (Reading l) relations r D a b) (x : String) :
    (uses s.left.body).contains x = r.left.freeFvarNames.contains x := s.left.leftReads x

theorem Schema.leftOrder (s : Schema (Reading l) relations r D a b) :
    (ports s.left.body).map Prod.fst = r.left.freeFvarNames :=
  (port_names _).trans s.left.names

theorem Schema.rightOrder (s : Schema (Reading l) relations r D a b) :
    (ports s.right.body).map Prod.fst = r.right.freeFvarNames :=
  (port_names _).trans s.right.names

end Mettapedia.GSLT.LanguageDef.SchemaReadback

#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.schema_of_typing
#print axioms Mettapedia.GSLT.LanguageDef.SchemaReadback.Schema.leftReads
