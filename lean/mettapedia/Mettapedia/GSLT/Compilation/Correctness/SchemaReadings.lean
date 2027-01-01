module

public import Mettapedia.GSLT.Compilation.Correctness.TypedSourceContexts
public import Mettapedia.GSLT.LanguageDef.SchemaAddresses
public import Mettapedia.GSLT.LanguageDef.SortedSchemaReading

/-!
# All typed readings of an authored rewrite

A choice fixes a source position and a typing of its variables. When
a variable lacks an annotation, every assignment of a declared sort
is available. A typing of each side and of the premises reconstructs
an application in the binding signature at every term position.

Erasing only this evidence recovers the same ordered rewrite, including
its label, premise addresses, original terms and binder names.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SchemaReadings

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef
open SchemaReadback
open EquationSemantics (BinderScope)
open SortedRewriting
open TypedSourceContexts (ruleBody accepts)

universe u v

def assigned (r : RewriteRule) (extra : Declarations) : RewriteRule :=
  {r with typeContext := r.typeContext ++ extra}

theorem assigned_body (r : RewriteRule) (extra : Declarations) :
    ruleBody (assigned r extra) = ruleBody r := rfl

theorem assigned_pattern (r : RewriteRule) (extra : Declarations) (site : RulePatternSite) :
    RuleBinding.sitePattern? (assigned r extra) site = RuleBinding.sitePattern? r site := by
  cases site <;> rfl

abbrev Position (l : LanguageDef.Source) := Fin l.rewrites.length

def Fits (l : LanguageDef.Source) (i : Position l) (extra : Declarations) : Prop :=
  accepts l (.ofRule (CoreReduction.bindNamesRule (l.rewrites.get i))) extra

structure Choice (l : LanguageDef.Source) (relations : List LogicRelationDecl) (W : Evidence.{u}) where
  position : Position l
  extra : Declarations
  fits : Fits l position extra
  scope : BinderScope
  input : TypeExpr
  output : TypeExpr
  schema : Schema W relations (assigned (l.rewrites.get position) extra) scope input output

abbrev Source (l : LanguageDef.Source) (relations : List LogicRelationDecl) := Choice l relations (Typed l)
abbrev Compiled (l : LanguageDef.Source) (relations : List LogicRelationDecl) := Choice l relations (Reading l)

variable {l : LanguageDef.Source} {relations : List LogicRelationDecl}
  {W : Evidence.{u}} {V : Evidence.{v}} {i : Position l} {extra : Declarations}
  {D : BinderScope} {a b : TypeExpr}

def Choice.map (go : Convert W V) (x : Choice l relations W) : Choice l relations V :=
  ⟨x.position,x.extra,x.fits,x.scope,x.input,x.output,x.schema.map go⟩

noncomputable def reconstruct (x : Source l relations) : Compiled l relations :=
  x.map chooseReading

/-- All choices of the object evidence at the same position preserve
the exact same records, independently of aliases or carrier selection. -/
theorem order (x : Compiled l relations) :
    x.schema.locations.map Occurrence.observation = records (l.rewrites.get x.position) :=
  x.schema.order

theorem located (x : Compiled l relations) {o : Occurrence}
    (member : o ∈ x.schema.locations) :
    ∃ t, RuleBinding.sitePattern? (l.rewrites.get x.position) o.address = some t ∧
      o.term = some t ∧ o.calls.map Prod.fst = t.freeFvarNames := by
  have found := x.schema.located member
  rw [assigned_pattern] at found
  exact found

theorem read_left (x : Compiled l relations) (name : String) :
    (uses x.schema.left.body).contains name =
      (l.rewrites.get x.position).left.freeFvarNames.contains name :=
  x.schema.leftReads name

def FormsAt (l : LanguageDef.Source) (relations : List LogicRelationDecl) (i : Position l)
    (extra : Declarations) (D : BinderScope) (a b : TypeExpr) : Prop :=
  Fits l i extra ∧ Nonempty (Schema (Typed l) relations (assigned (l.rewrites.get i) extra) D a b)

theorem from_sides (fits : Fits l i extra)
    (sides : Sides l (assigned (l.rewrites.get i) extra) D a b)
    (premises : Conditions (Typed l) relations D (convention (assigned (l.rewrites.get i) extra) D)
      (premiseContext (assigned (l.rewrites.get i) extra)) 0 (l.rewrites.get i).premises) :
    FormsAt l relations i extra D a b :=
  ⟨fits,⟨⟨sides.left,sides.right,premises⟩⟩⟩

theorem from_ordinary (fits : Fits l i extra)
    (binding : (l.rewrites.get i).bindings = none)
    (typed : RuleTyping l (assigned (l.rewrites.get i) extra) D a)
    (premises : PremisesTyped l relations D (premiseContext (assigned (l.rewrites.get i) extra))
      (l.rewrites.get i).premises) :
    FormsAt l relations i extra D a a :=
  ⟨fits,ordinary binding typed premises⟩

/-- Source typing is sufficient, including when a premise introduces
a new variable or a carrier has several presentations. -/
theorem reads (h : FormsAt l relations i extra D a b) :
    ∃ y : Compiled l relations, y.position = i ∧ y.extra = extra ∧ y.scope = D ∧
      y.input = a ∧ y.output = b ∧ y.schema.locations.map Occurrence.observation =
        records (l.rewrites.get i) := by
  obtain ⟨valid,⟨x⟩⟩ := h
  let y := reconstruct (l := l) (relations := relations) ⟨i,extra,valid,D,a,b,x⟩
  exact ⟨y,rfl,rfl,rfl,rfl,rfl,order y⟩

/-- One source can have more than one formation, including at the same
source index and result sort. -/
theorem distinct_inputs {extra' : Declarations} {D' : BinderScope} {a' b' : TypeExpr}
    (first : FormsAt l relations i extra D a b)
    (second : FormsAt l relations i extra' D' a' b') (different : a ≠ a') :
    ∃ x y : Compiled l relations, x.position = i ∧ y.position = i ∧ x.input = a ∧
      y.input = a' ∧ x ≠ y := by
  obtain ⟨x,xp,_,_,xa,_⟩ := reads first
  obtain ⟨y,yp,_,_,ya,_⟩ := reads second
  exact ⟨x,y,xp,yp,xa,ya,fun h => different (xa.symm.trans ((congrArg Choice.input h).trans ya))⟩

def WellFormed (l : LanguageDef.Source) (relations : List LogicRelationDecl) : Prop :=
  ∀ i : Position l, ∃ extra D a b, FormsAt l relations i extra D a b

theorem source_iff : WellFormed l relations ↔
    Function.Surjective (fun x : Source l relations => x.position) := by
  constructor
  · intro h n
    obtain ⟨ctx,scope,u,v,fits,⟨schema⟩⟩ := h n
    exact ⟨⟨n,ctx,fits,scope,u,v,schema⟩,rfl⟩
  · intro h n
    obtain ⟨x,rfl⟩ := h n
    exact ⟨x.extra,x.scope,x.input,x.output,x.fits,⟨x.schema⟩⟩

theorem covered (ok : WellFormed l relations) :
    Function.Surjective (fun x : Compiled l relations => x.position) := by
  intro i
  obtain ⟨extra,D,a,b,h⟩ := ok i
  obtain ⟨x,found,_⟩ := reads h
  exact ⟨x,found⟩

end Mettapedia.GSLT.Compilation.Correctness.SchemaReadings

#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaReadings.reads
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaReadings.located
#print axioms Mettapedia.GSLT.Compilation.Correctness.SchemaReadings.covered
