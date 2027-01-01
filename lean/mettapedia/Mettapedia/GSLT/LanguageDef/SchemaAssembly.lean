module

public import Mettapedia.GSLT.LanguageDef.SchemaReadback

/-!
# Assembly of source operations in an open binding signature

The same operations assemble capture-based and declaration-based
schemas. In particular a constructor argument is opened at the binding
arity supplied by the actual argument, while a standalone lambda
retains its own operator. The choice of a collection constructor is a
position in the original declaration list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.SchemaReadback

open Mettapedia.OSLF.Binding (Signature Term Args Var MetaArity)
open Mettapedia.OSLF.MeTTaIL.Syntax
open BindingSyntax (Operator ParameterScope ParameterScopes variableIndex)
open WellSorted (FreeTypeContext MatchesParameterRepresentation parameterType? UsesBareCollection)
open EquationSemantics (BinderScope)

variable (l : LanguageDef.Source) (f : FreeTypeContext) (D : BinderScope) (m : Style)
  (Γ : List TypeExpr) (p : Pattern) (s : TypeExpr)

def Realized (z : Ports) : Prop := ∃ t : Object l f D Γ s, render m.spelling t = some p ∧ visits m.locals t = z

/-- At the outermost binder keep the actual opened argument. A
constructor consumes it directly. All other uses can form the lambda. -/
def Built (z : Ports) : Prop :=
  match p with
  | .lambda _ b => ∃ a t, s = .arrow a t ∧ Realized l f D m (a :: Γ) b t z
  | .multiLambda n _ b => ∃ a t, s = .arrow (.multiBinder a) t ∧
      Realized l f D m (List.replicate n a ++ Γ) b t z
  | _ => Realized l f D m Γ p s z

def BuiltFields (ps : List Pattern) (params : List TermParam) (z : Ports) : Prop :=
  ∃ (as : List (List TypeExpr × TypeExpr)) (slots : ParameterScopes params as)
    (decoration : Hints slots) (args : Arguments l f D as Γ),
    renderFields m.spelling slots decoration args = some ps ∧ visitsArgs m.locals args = z

def BuiltElements (xs : List Pattern) (a : TypeExpr) (z : Ports) : Prop :=
  ∃ args : Arguments l f D (List.replicate xs.length ([],a)) Γ,
    renderArgs m.spelling args = some xs ∧ visitsArgs m.locals args = z

def BuiltRest (k : CollType) (a : TypeExpr) : Option String → Ports → Prop
  | none,z => z = []
  | some x,z => Realized l f D m Γ (.fvar x) (.collection k a) z

variable {l f D m Γ p s} {locals : List String} {α β : Ports}

theorem Built.realized (b : Built l f D m Γ p s α) : Realized l f D m Γ p s α := by
  cases p <;> try exact b
  case lambda x body =>
    obtain ⟨a,t,rfl,u,h,hp⟩ := b
    refine ⟨.op (.inl ⟨.lambda a t,x⟩) (.cons u .nil), ?_,?_⟩
    · change (render m.spelling u).bind (fun v => some (Pattern.lambda x v)) = _
      rw [h]; rfl
    · change visits m.locals u ++ [] = _
      rw [List.append_nil,hp]
  case multiLambda n xs body =>
    obtain ⟨a,t,rfl,u,h,hp⟩ := b
    refine ⟨.op (.inl ⟨.multiLambda a t n,xs⟩) (.cons u .nil), ?_,?_⟩
    · change (render m.spelling u).bind (fun v => some (Pattern.multiLambda n xs v)) = _
      rw [h]; rfl
    · change visits m.locals u ++ [] = _
      rw [List.append_nil,hp]

theorem variable_exists :
    ∀ {Γ : List TypeExpr} {i : Nat} {s : TypeExpr}, Γ[i]? = some s →
      ∃ v : Var Γ s, variableIndex v = i
  | [],_,_,h => by contradiction
  | _ :: _,0,_,h => by cases h; exact ⟨.zero,rfl⟩
  | _ :: _,i+1,_,h => by
    obtain ⟨v,e⟩ := variable_exists (i := i) h
    exact ⟨.succ v,congrArg Nat.succ e⟩

theorem bvar {i : Nat} (valid : Γ[i]? = some s) : Built l f D m Γ (.bvar i) s [] := by
  obtain ⟨v,rfl⟩ := variable_exists valid
  exact ⟨.var v,rfl,rfl⟩

def formal {x : String} (slot : f x = some s)
    (args : Arguments l f D ((D x).map fun a => ([],a)) Γ) : Object l f D Γ s :=
  .op (.inr (.mk (declaration := slots l f D) (⟨(x,s),slot⟩ : Formal f))) args

theorem fvar {x : String} (slot : f x = some s)
    (args : Arguments l f D ((D x).map fun a => ([],a)) Γ) :
    Built l f D (.source locals) Γ (.fvar x) s [(x,renderArgs (some locals) args)] := ⟨formal slot args,rfl,rfl⟩

theorem lambda {x : Option String} {a : TypeExpr}
    (b : Built l f D m (a :: Γ) p s α) : Built l f D m Γ (.lambda x p) (.arrow a s) α :=
  ⟨a,s,rfl,b.realized⟩

theorem multi {n : Nat} {xs : List String} {a : TypeExpr}
    (b : Built l f D m (List.replicate n a ++ Γ) p s α) :
    Built l f D m Γ (.multiLambda n xs p) (.arrow (.multiBinder a) s) α :=
  ⟨a,s,rfl,b.realized⟩

theorem substitution {a : TypeExpr} {v : Pattern}
    (b : Built l f D m (a :: Γ) p s α) (u : Built l f D m Γ v a β) :
    Built l f D m Γ (.subst p v) s (α ++ β) := by
  obtain ⟨body,e,ep⟩ := b.realized
  obtain ⟨value,g,gp⟩ := u.realized
  refine ⟨.op (.inl ⟨.subst a s,()⟩) (.cons body (.cons value .nil)), ?_,?_⟩
  · change (render m.spelling body).bind (fun x => (render m.spelling value).bind fun y => some (Pattern.subst x y)) = _
    rw [e,g]; rfl
  · change visits m.locals body ++ (visits m.locals value ++ []) = _
    rw [List.append_nil,ep,gp]

theorem noFields : BuiltFields l f D m Γ [] [] [] := ⟨[],.nil,(),.nil,rfl,rfl⟩

theorem prepend {param : TermParam} {ps : List Pattern} {params : List TermParam}
    {bs : List TypeExpr} {a : TypeExpr} {b : Pattern}
    (slot : ParameterScope param bs a) (hint : Hint slot)
    (head : Realized l f D m (bs ++ Γ) b a α)
    (tail : BuiltFields l f D m Γ ps params β) :
    BuiltFields l f D m Γ (wrap slot hint b :: ps) (param :: params) (α ++ β) := by
  obtain ⟨t,ht,hp⟩ := head
  obtain ⟨as,slots,names,args,ha,ap⟩ := tail
  refine ⟨(bs,a) :: as,.cons slot slots,(hint,names),.cons t args, ?_,?_⟩
  · change (render m.spelling t).bind (fun x => (renderFields m.spelling slots names args).bind fun ys =>
      some (wrap slot hint x :: ys)) = _
    rw [ht,ha]; rfl
  · exact congrArg₂ List.append hp ap

theorem nextField {param : TermParam} {ps : List Pattern} {params : List TermParam}
    (shape : MatchesParameterRepresentation param p) (expected : parameterType? param = some s)
    (head : Built l f D m Γ p s α) (tail : BuiltFields l f D m Γ ps params β) :
    BuiltFields l f D m Γ (p :: ps) (param :: params) (α ++ β) := by
  cases param with
  | simple x t =>
    obtain rfl := Option.some.inj expected
    exact prepend (.simple x t) () head.realized tail
  | abstractionNamed name x t =>
    obtain ⟨hint,body,rfl⟩ :=
      (WellSorted.matchesParameterRepresentation_abstractionNamed_iff _ _ _ _).mp shape
    obtain ⟨a,b,rfl,ready⟩ := head
    cases t <;> simp only [parameterType?,Option.some.injEq,TypeExpr.arrow.injEq,reduceCtorEq] at expected
    case base base =>
      obtain ⟨rfl,rfl⟩ := expected
      exact prepend (.abstractionBase name x base) hint ready tail
    case arrow u v =>
      obtain ⟨rfl,rfl⟩ := expected
      exact prepend (.abstraction name x u v) hint ready tail
  | multiAbstractionNamed names x t =>
    obtain ⟨n,hints,body,rfl⟩ :=
      (WellSorted.matchesParameterRepresentation_multiAbstractionNamed_iff _ _ _ _).mp shape
    obtain ⟨a,b,rfl,ready⟩ := head
    cases t with
    | base base =>
      simp only [parameterType?,Option.some.injEq,TypeExpr.arrow.injEq,TypeExpr.multiBinder.injEq] at expected
      obtain ⟨rfl,rfl⟩ := expected
      exact prepend (.multiAbstractionBase names x base n) hints ready tail
    | arrow u v =>
      cases u <;> simp only [parameterType?,Option.some.injEq,TypeExpr.arrow.injEq,
        TypeExpr.multiBinder.injEq,reduceCtorEq] at expected
      case multiBinder u =>
        obtain ⟨rfl,rfl⟩ := expected
        exact prepend (.multiAbstraction names x u v n) hints ready tail
    | _ => contradiction

theorem constructAt {r : GrammarRule} {ps : List Pattern} (index : Alias l r)
    (ordinary : ¬ UsesBareCollection r) (args : BuiltFields l f D m Γ ps r.params α) :
    ∃ (as : List (List TypeExpr × TypeExpr)) (slots : ParameterScopes r.params as)
      (decoration : Hints slots) (xs : Arguments l f D as Γ),
      render m.spelling (l := l) (f := f) (D := D) (Γ := Γ) (s := .base r.category)
        (.op (.inl ⟨.constructor r ((alias_iff r).mp ⟨index⟩) ordinary slots,
          index,decoration⟩) xs) = some (.apply r.label ps) ∧ visitsArgs m.locals xs = α := by
  obtain ⟨as,slots,hints,values,ok,hp⟩ := args
  exact ⟨as,slots,hints,values,(by unfold render; simp [ok]),hp⟩

theorem construct {r : GrammarRule} {ps : List Pattern} (index : Alias l r)
    (ordinary : ¬ UsesBareCollection r) (args : BuiltFields l f D m Γ ps r.params α) :
    Built l f D m Γ (.apply r.label ps) (.base r.category) α := by
  obtain ⟨_,_,_,_,checked,hp⟩ := constructAt index ordinary args
  exact ⟨_,checked,hp⟩

theorem noElements : BuiltElements l f D m Γ [] s [] := ⟨.nil,rfl,rfl⟩

theorem nextElement {ps : List Pattern} (first : Built l f D m Γ p s α)
    (rest : BuiltElements l f D m Γ ps s β) : BuiltElements l f D m Γ (p :: ps) s (α ++ β) := by
  obtain ⟨x,hx,xp⟩ := first.realized
  obtain ⟨xs,hs,xsp⟩ := rest
  refine ⟨.cons x xs,?_,congrArg₂ List.append xp xsp⟩
  change (render m.spelling x).bind (fun t => (renderArgs m.spelling xs).bind fun ts => some (t :: ts)) = _
  rw [hx,hs]; rfl

def snoc (v : Object l f D Γ s) : {as : List (List TypeExpr × TypeExpr)} →
    Arguments l f D as Γ → Arguments l f D (as ++ [([],s)]) Γ
  | _,.nil => .cons v .nil
  | _,.cons x xs => .cons x (snoc v xs)

theorem project_snoc (style : Option (List String)) {v : Object l f D Γ s} {q : Pattern} (last : render style v = some q) :
    ∀ {as} (args : Arguments l f D as Γ) {ps}, renderArgs style args = some ps →
      renderArgs style (snoc v args) = some (ps ++ [q])
  | _,.nil,_,h => by
    cases h
    change (render style v).bind (fun x => some [x]) = _
    rw [last]; rfl
  | _,.cons x xs,_,h => by
    rw [renderArgs] at h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ps,hs,eq⟩ := Option.bind_eq_some_iff.mp h
    obtain rfl := Option.some.inj eq
    change (render style x).bind (fun t => (renderArgs style (snoc v xs)).bind fun ts => some (t :: ts)) = _
    rw [hp,project_snoc style last xs hs]; rfl

theorem ports_snoc (localNames : List String) (v : Object l f D Γ s) :
    ∀ {as} (args : Arguments l f D as Γ),
      visitsArgs localNames (snoc v args) = visitsArgs localNames args ++ visits localNames v
  | _,.nil => by simp [snoc,visitsArgs]
  | _,.cons x xs => by simp [snoc,visitsArgs,ports_snoc localNames v xs,List.append_assoc]

theorem openElements {ps : List Pattern} {k : CollType} {tail : Option String}
    (items : BuiltElements l f D m Γ ps s α) (rest : BuiltRest l f D m Γ k s tail β) :
    ∃ args : Arguments l f D (collectionArity k s ps.length tail.isSome) Γ,
      (renderArgs m.spelling args).bind (readCollection k ps.length tail.isSome) =
        some (.collection k ps tail) ∧ visitsArgs m.locals args = α ++ β := by
  obtain ⟨xs,hs,xp⟩ := items
  cases tail with
  | none =>
    change β = [] at rest
    rw [rest,List.append_nil]
    refine ⟨xs,?_,xp⟩
    change (renderArgs m.spelling xs).bind (readCollection k ps.length false) = _
    rw [hs]; rfl
  | some x =>
    obtain ⟨v,hv,vp⟩ := rest
    refine ⟨snoc v xs,?_,(ports_snoc m.locals v xs).trans (congrArg₂ List.append xp vp)⟩
    change (renderArgs m.spelling (snoc v xs)).bind (readCollection k ps.length true) = _
    rw [project_snoc m.spelling hv _ hs]
    simp [readCollection]

theorem collection {ps : List Pattern} {k : CollType} {tail : Option String}
    (items : BuiltElements l f D m Γ ps s α) (rest : BuiltRest l f D m Γ k s tail β) :
    Built l f D m Γ (.collection k ps tail) (.collection k s) (α ++ β) := by
  obtain ⟨args,h,hp⟩ := openElements items rest
  exact ⟨.op (.inl ⟨.collection k s ps.length, tail.isSome⟩) args,h,hp⟩

theorem bareAt {r : GrammarRule} {name : String} {ps : List Pattern} {k : CollType}
    {tail : Option String} (index : Alias l r)
    (shape : r.bareParams = [.simple name (.collection k s)])
    (items : BuiltElements l f D m Γ ps s α) (rest : BuiltRest l f D m Γ k s tail β) :
    ∃ args : Arguments l f D (collectionArity k s ps.length tail.isSome) Γ,
      render m.spelling (l := l) (f := f) (D := D) (Γ := Γ) (s := .base r.category)
        (.op (.inl ⟨.collectionConstructor r ((alias_iff r).mp ⟨index⟩) name k s shape ps.length,
          index,tail.isSome⟩) args) = some (.collection k ps tail) ∧ visitsArgs m.locals args = α ++ β := by
  obtain ⟨args,h⟩ := openElements items rest
  exact ⟨args,h⟩

theorem bare {r : GrammarRule} {name : String} {ps : List Pattern} {k : CollType}
    {tail : Option String} (index : Alias l r)
    (shape : r.bareParams = [.simple name (.collection k s)])
    (items : BuiltElements l f D m Γ ps s α) (rest : BuiltRest l f D m Γ k s tail β) :
    Built l f D m Γ (.collection k ps tail) (.base r.category) (α ++ β) := by
  obtain ⟨_,h,hp⟩ := bareAt index shape items rest
  exact ⟨_,h,hp⟩

end Mettapedia.GSLT.LanguageDef.SchemaReadback
