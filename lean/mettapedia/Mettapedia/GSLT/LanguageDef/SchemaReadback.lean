module

public import Mettapedia.GSLT.LanguageDef.BindingSignature
public import Mettapedia.GSLT.LanguageDef.ScopedSchemaTyping
public import Mettapedia.OSLF.Syntax.ContextualFamily

/-!
# Intrinsic schemas with exact occurrence readback

The object part of a schema uses the binding operators of the language.
A use records which declaration was chosen and the names of its binders.
At an open collection a final argument has the sort of the collection,
after the individual element arguments. A contextual formal is the
ordinary scoped application of the formal to its actual arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.Binding (Signature Term Args Var MetaArity)
open Mettapedia.OSLF.Binding.ContextualFamily (signature)
open Mettapedia.OSLF.MeTTaIL.Syntax
open BindingSyntax (Operator ParameterScope ParameterScopes signatureOf variableIndex)
open WellSorted (FreeTypeContext)
open EquationSemantics (BinderScope)

variable {l : LanguageDef.Source} {s : TypeExpr} {Γ : List TypeExpr}

/-- A physical declaration position, even for equal printed signatures. -/
abbrev Alias (l : LanguageDef.Source) (r : GrammarRule) := {i : Fin l.terms.length // l.terms.get i = r}

theorem alias_iff (r : GrammarRule) : Nonempty (Alias l r) ↔ r ∈ l.terms := by
  rw [List.mem_iff_get]
  exact ⟨fun ⟨i⟩ => ⟨i.val,i.property⟩,fun ⟨i,h⟩ => ⟨⟨i,h⟩⟩⟩

def Hint : {p : TermParam} → {bs : List TypeExpr} → {t : TypeExpr} →
    ParameterScope p bs t → Type
  | _,_,_,.simple .. => Unit
  | _,_,_,.abstraction .. | _,_,_,.abstractionBase .. => Option String
  | _,_,_,.multiAbstraction .. | _,_,_,.multiAbstractionBase .. => List String

def Hints : {ps : List TermParam} → {arity : List (List TypeExpr × TypeExpr)} →
    ParameterScopes ps arity → Type
  | _,_,.nil => Unit
  | _,_,.cons a rest => Hint a × Hints rest

def wrap {p bs t} : (slot : ParameterScope p bs t) → Hint slot → Pattern → Pattern
  | .simple ..,_,b => b
  | .abstraction ..,x,b | .abstractionBase ..,x,b => .lambda x b
  | .multiAbstraction _ _ _ _ n,xs,b | .multiAbstractionBase _ _ _ n,xs,b => .multiLambda n xs b

theorem wrap_names {p bs t} (slot : ParameterScope p bs t) (h : Hint slot) (b : Pattern) :
    (wrap slot h b).freeFvarNames = b.freeFvarNames := by cases slot <;> rfl

/-- Only collection operators admit a trailing remainder argument. -/
def Annotation : {t : TypeExpr} → Operator l t → Type
  | _,.constructor r _ _ slots => Alias l r × Hints slots
  | _,.collectionConstructor r .. => Alias l r × Bool
  | _,.lambda .. => Option String
  | _,.multiLambda .. => List String
  | _,.subst .. => Unit
  | _,.collection .. => Bool

def collectionArity (k : CollType) (e : TypeExpr) (n : Nat) (tail : Bool) :
    List (List TypeExpr × TypeExpr) :=
  if tail then List.replicate n ([],e) ++ [([],TypeExpr.collection k e)] else List.replicate n ([],e)

def fields : {t : TypeExpr} → (op : Operator l t) → Annotation op →
    List (List TypeExpr × TypeExpr)
  | _,.collectionConstructor _ _ _ k e _ n,d => collectionArity k e n d.2
  | _,.collection k e n,tail => collectionArity k e n tail
  | _,.constructor _ _ _ (arity := as) _,_ => as
  | _,.lambda a b,_ => [([a],b)]
  | _,.multiLambda a b n,_ => [(List.replicate n a,b)]
  | _,.subst a b,_ => [([a],b),([],a)]

abbrev objects (l : LanguageDef.Source) : Signature where
  Srt := TypeExpr
  Op t := Σ op : Operator l t, Annotation op
  arity op := fields op.1 op.2

abbrev Formal (f : FreeTypeContext) := {p : String × TypeExpr // f p.1 = some p.2}

def slots (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) : Formal f → MetaArity (objects l) :=
  fun x => (D x.val.1,x.val.2)

abbrev schemas (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) :=
  signature (objects l) (slots l f D)

variable {f : FreeTypeContext} {D : BinderScope}

abbrev Object (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope)
    (Γ : List TypeExpr) (s : TypeExpr) := Term (schemas l f D) Γ s

abbrev Arguments (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope)
    (as : List (List TypeExpr × TypeExpr)) (Γ : List TypeExpr) := Args (schemas l f D) as Γ

mutual
/-- The order and multiplicity of the formals read by a term. -/
def uses : {Γ : List TypeExpr} → {s : TypeExpr} → Object l f D Γ s → List String
  | _,_,.var _ => []
  | _,_,.op (.inr (.mk i)) _ => [i.val.1]
  | _,_,.op (.inl _) args => argumentUses args

def argumentUses : {as : List (List TypeExpr × TypeExpr)} → {Γ : List TypeExpr} →
    Arguments l f D as Γ → List String
  | _,_,.nil => []
  | _,_,.cons t ts => uses t ++ argumentUses ts
end

def readCollection (k : CollType) (n : Nat) (tail : Bool) (xs : List Pattern) : Option Pattern := do
  if tail then
    let [.fvar x] := xs.drop n | none
    return .collection k (xs.take n) (some x)
  return .collection k xs none

/-- The principal occurrence reads as a formal with its arguments
recorded at the site. Inside a supplied argument a positive-arity
formal is written with all arguments. Locally bound members keep
their lexical spelling in either position. -/
inductive Style
  | source (locals : List String)
  | operand (locals : List String)

def Style.spelling : Style → Option (List String)
  | .source _ => none
  | .operand locals => some locals

def Style.locals : Style → List String
  | .source xs | .operand xs => xs

mutual
def render (style : Option (List String)) : {Γ : List TypeExpr} → {s : TypeExpr} → Object l f D Γ s → Option Pattern
  | _,_,.var p => return .bvar (variableIndex p)
  | _,_,.op (.inr (.mk i)) args =>
    if (style.any fun locals => !locals.contains i.val.1) && !(D i.val.1).isEmpty then
      return .apply Pattern.evalHead (.fvar i.val.1 :: (← renderArgs style args))
    else return .fvar i.val.1
  | _,_,.op (.inl ⟨.constructor r _ _ ps,d⟩) args =>
    return .apply r.label (← renderFields style ps d.2 args)
  | _,_,.op (.inl ⟨.collectionConstructor _ _ _ k _ _ n,d⟩) args =>
    do readCollection k n d.2 (← renderArgs style args)
  | _,_,.op (.inl ⟨.lambda _ _,x⟩) args =>
    match args with
    | .cons b .nil => return .lambda x (← render style b)
  | _,_,.op (.inl ⟨.multiLambda _ _ n,xs⟩) args =>
    match args with
    | .cons b .nil => return .multiLambda n xs (← render style b)
  | _,_,.op (.inl ⟨.subst _ _,_⟩) args =>
    match args with
    | .cons b (.cons v .nil) => return .subst (← render style b) (← render style v)
  | _,_,.op (.inl ⟨.collection k _ n,tail⟩) args =>
    do readCollection k n tail (← renderArgs style args)

def renderArgs (style : Option (List String)) : {as : List (List TypeExpr × TypeExpr)} → {Γ : List TypeExpr} →
    Arguments l f D as Γ → Option (List Pattern)
  | _,_,.nil => return []
  | _,_,.cons t ts => return (← render style t) :: (← renderArgs style ts)

def renderFields (style : Option (List String)) : {ps : List TermParam} → {as : List (List TypeExpr × TypeExpr)} →
    {Γ : List TypeExpr} → (params : ParameterScopes ps as) → Hints params →
    Arguments l f D as Γ → Option (List Pattern)
  | _,_,_,.nil,_,.nil => return []
  | _,_,_,.cons slot rest,metadata,.cons t ts =>
    return wrap slot metadata.1 (← render style t) :: (← renderFields style rest metadata.2 ts)
end

abbrev project (t : Object l f D Γ s) := render none t
abbrev projectArgs {as} (xs : Arguments l f D as Γ) := renderArgs none xs
abbrev projectFields {ps as} (slots : ParameterScopes ps as) (d : Hints slots)
    (xs : Arguments l f D as Γ) := renderFields none slots d xs

/-- The actual ordered argument list at each use. A failed argument
readback is visible separately from a nullary use. -/
abbrev Ports := List (String × Option (List Pattern))

mutual
def visits (locals : List String) : {Γ : List TypeExpr} → {s : TypeExpr} → Object l f D Γ s → Ports
  | _,_,.var _ => []
  | _,_,.op (.inr (.mk i)) args => [(i.val.1,renderArgs (some locals) args)]
  | _,_,.op (.inl _) args => visitsArgs locals args

def visitsArgs (locals : List String) : {as : List (List TypeExpr × TypeExpr)} → {Γ : List TypeExpr} →
    Arguments l f D as Γ → Ports
  | _,_,.nil => []
  | _,_,.cons t ts => visits locals t ++ visitsArgs locals ts
end

mutual
theorem visit_names (locals : List String) : ∀ {Γ s} (t : Object l f D Γ s), (visits locals t).map Prod.fst = uses t
  | _,_,.var _ => rfl
  | _,_,.op (.inr (.mk _)) _ => rfl
  | _,_,.op (.inl _) args => visitArgs_names locals args

theorem visitArgs_names (locals : List String) : ∀ {as Γ} (args : Arguments l f D as Γ),
    (visitsArgs locals args).map Prod.fst = argumentUses args
  | _,_,.nil => rfl
  | _,_,.cons t ts => by simp [visitsArgs,argumentUses,visit_names locals t,visitArgs_names locals ts]
end

abbrev ports (t : Object l f D Γ s) := visits [] t

theorem port_names (t : Object l f D Γ s) : (ports t).map Prod.fst = uses t :=
  visit_names [] t

theorem collection_names {k : CollType} {n : Nat} {tail : Bool} {xs : List Pattern} {p : Pattern}
    (read : readCollection k n tail xs = some p) :
    Pattern.freeFvarNamesList xs = p.freeFvarNames := by
  cases tail with
  | false =>
    change some (.collection k xs none) = some p at read
    obtain rfl := Option.some.inj read
    simp [Pattern.freeFvarNames]
  | true =>
    simp only [readCollection,ite_true] at read
    split at read
    · rename_i x h
      obtain rfl := Option.some.inj read
      have names := congrArg Pattern.freeFvarNamesList (List.take_append_drop n xs)
      rw [h] at names
      simpa [Pattern.freeFvarNames] using names.symm
    · contradiction

mutual
/-- The order, repeats and collection rest positions computed from the
intrinsic schema are exactly the names visible in the source. -/
theorem project_names :
    ∀ {Γ s} (t : Object l f D Γ s) {p : Pattern}, project t = some p →
      uses t = p.freeFvarNames
  | _,_,.var v,_,h => by cases h; rfl
  | _,_,.op (.inr (.mk i)) args,_,h => by cases h; rfl
  | _,_,.op (.inl ⟨.constructor r _ _ ps,d⟩) args,_,h => by
    rw [project,render] at h
    obtain ⟨xs,hs,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    exact field_names ps d.2 args hs
  | _,_,.op (.inl ⟨.collectionConstructor r h n k e shape count,d⟩) args,_,read => by
    rw [project,render] at read
    obtain ⟨xs,hs,eq⟩ := Option.bind_eq_some_iff.mp read
    exact (argument_names args hs).trans (collection_names eq)
  | _,_,.op (.inl ⟨.lambda a b,x⟩) args,_,h =>
    match args with
    | .cons t .nil => by
      rw [project,render] at h
      obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj eq
      simpa only [uses,argumentUses,List.append_nil,Pattern.freeFvarNames] using project_names t hp
  | _,_,.op (.inl ⟨.multiLambda a b n,xs⟩) args,_,h =>
    match args with
    | .cons t .nil => by
      rw [project,render] at h
      obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp h
      obtain rfl := Option.some.inj eq
      simpa only [uses,argumentUses,List.append_nil,Pattern.freeFvarNames] using project_names t hp
  | _,_,.op (.inl ⟨.subst a b,_⟩) args,_,h =>
    match args with
    | .cons t (.cons u .nil) => by
        rw [project,render] at h
        obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
        obtain ⟨q,hq,eq⟩ := Option.bind_eq_some_iff.mp h
        obtain rfl := Option.some.inj eq
        simp only [uses,argumentUses,List.append_nil,Pattern.freeFvarNames,
          project_names t hp,project_names u hq]
  | _,_,.op (.inl ⟨.collection k e n,tail⟩) args,_,h => by
    rw [project,render] at h
    obtain ⟨xs,hs,eq⟩ := Option.bind_eq_some_iff.mp h
    exact (argument_names args hs).trans (collection_names eq)
termination_by structural _ _ t => t

theorem argument_names :
    ∀ {as Γ} (args : Arguments l f D as Γ) {ps}, projectArgs args = some ps →
      argumentUses args = Pattern.freeFvarNamesList ps
  | _,_,.nil,_,h => by cases h; rfl
  | _,_,.cons t ts,_,h => by
    rw [projectArgs,renderArgs] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps,hs,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    exact congrArg₂ List.append (project_names t hp) (argument_names ts hs)
termination_by structural _ _ args => args

theorem field_names :
    ∀ {ps as Γ} (slots : ParameterScopes ps as) (d : Hints slots)
      (args : Arguments l f D as Γ) {xs}, projectFields slots d args = some xs →
      argumentUses args = Pattern.freeFvarNamesList xs
  | _,_,_,.nil,_,.nil,_,h => by cases h; rfl
  | _,_,_,.cons slot slots,d,.cons t ts,_,h => by
    rw [projectFields,renderFields] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs,hx,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    rw [Pattern.freeFvarNamesList,wrap_names]
    exact congrArg₂ List.append (project_names t hp) (field_names slots d.2 ts hx)
termination_by structural _ _ _ _ _ args => args
end

end Mettapedia.GSLT.LanguageDef.SchemaReadback
