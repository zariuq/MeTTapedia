module

public import Mettapedia.GSLT.Compilation.Correctness.DependentObjects
import Mettapedia.Data.List.ExceptMapM

/-!
# The grammatical shape of a dependent operation

Binding resolution needs the order of the fields and the outer
constructors of their domains. The domain in the telescope remains the
type of a field. In particular two fibres over the same family have
the same grammatical category and can require different derivations.

A shape can be used uniformly only if every substitution in the
telescope leaves it unchanged. The projection below has that property,
including for an open function type and for a collection of indexed
elements. The operation retains its place in the resolved signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ConstructorNames (collTyName)
open Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode (Decode)

variable {n m : Nat} (e : Entry)

def family (name : DeclName) (arity : Nat) : Option TypeExpr := do
  let i ← e.view.find? fun i => i.source.available && i.source.kind == .family &&
    i.name == name && i.before.arity == arity
  return .base i.source.label

def rigid : Term n → Option (DeclName × Nat)
  | .const c => some (c,0)
  | .app f _ => (rigid f).map fun (c,k) => (c,k+1)
  | _ => none

def container (c : DeclName) : Option CollType :=
  [.hashBag,.hashSet,.vec].find? fun k => c == collTyName k

def shape : {n : Nat} → Term n → Option TypeExpr
  | _,.const c => family e c 0
  | _,.app f x => do
    let (c,k) ← rigid f
    match container c with
    | none => family e c (k+1)
    | some kind =>
      guard (k = 0)
      return .collection kind (← shape x)
  | _,.pi a b => return .arrow (← shape a) (← shape b)
  | _,_ => none

theorem rigid_subst {f : Term n} {v} (h : rigid f = some v) (σ : Assignment n m) :
    rigid (subst σ f) = some v := by
  induction f generalizing v with
  | const => exact h
  | app f x ih =>
    obtain ⟨p,hp,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [subst,rigid,ih hp]; rfl
  | _ => cases h

theorem shape_subst {a : Term n} {u} (h : shape e a = some u) (σ : Assignment n m) :
    shape e (subst σ a) = some u := by
  induction a generalizing u m with
  | const => exact h
  | app f x _ ih =>
    cases seen : rigid f with
    | none => simp [shape,seen] at h
    | some v =>
      obtain ⟨c,k⟩ := v
      rw [subst,shape,rigid_subst seen]
      rw [shape,seen] at h
      cases kind : container c with
      | none => simpa only [kind,bind,Option.bind_some] using h
      | some t =>
        simp only [kind,bind,pure,Option.bind_some,Option.bind_eq_some_iff] at h
        obtain ⟨a,ok,b,left,right⟩ := h
        simp only [kind,ih left σ,bind,pure,Option.bind_some,ok]
        exact right
  | pi a b ha hb =>
    simp only [shape,bind,pure,Option.bind_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,eq⟩ := h
    simp only [subst,shape,ha hx σ,hb hy (liftSub σ),bind,pure,Option.bind_some]
    exact eq
  | _ => cases h

def domains (Δ : Context n) : List (Term n) := List.ofFn fun i => Δ.lookup i.rev

def parameters (Δ : Context n) := (domains Δ).mapM (shape e)

/-- Each parameter remains the category of the type at the corresponding
field check in the instantiated telescope. -/
theorem parameter_subst {Δ : Context n} {ts : List TypeExpr}
    (ok : parameters e Δ = some ts) (σ : Assignment n m) :
    ts.length = n ∧ ∀ j : Fin n,
      shape e (subst σ (Δ.lookup j.rev)) = ts[j.val]? := by
  obtain ⟨len,reads⟩ := List.forall₂_iff_get.mp (List.mapM_eq_some_iff_forall₂.mp ok)
  have length : ts.length = n := by simpa [domains] using len.symm
  refine ⟨length,fun j => ?_⟩
  have inside := j.isLt.trans_eq length.symm
  rw [List.getElem?_eq_getElem inside]
  apply shape_subst
  simpa [domains] using reads j.val (by simp [domains]) inside


def parameter (name : String) : TypeExpr → TermParam
  | .arrow a b => .abstraction name (.arrow a b)
  | t => .simple name t

@[simp] theorem parameter_shape (name : String) (u : TypeExpr) :
    (parameter name u).typeExpr = u := by cases u <;> rfl

def production (i : ConstructorNames.Interpretation) : Option GrammarRule := do
  let .base cat ← shape e i.before.result | none
  let ts ← parameters e i.before.arguments
  guard (i.source.fields.length = ts.length)
  return {
    label := i.source.label, category := cat,
    params := i.source.fields.zipWith parameter ts,
    syntaxPattern := .terminal i.source.label :: i.source.fields.map SyntaxItem.nonTerminal,
    collectionRepresentation := .wrapped }

private theorem parameter_types (names : List String) (ts : List TypeExpr)
    (len : names.length = ts.length) :
    (names.zipWith parameter ts).map TermParam.typeExpr = ts := by
  induction names generalizing ts with
  | nil => cases ts <;> simp_all
  | cons name tail ih =>
    cases ts with
    | nil => simp at len
    | cons t ts =>
      simp only [List.length_cons,Nat.succ.injEq] at len
      simp only [List.zipWith_cons_cons,List.map_cons,parameter_shape,ih ts len]

theorem production_subst {i : ConstructorNames.Interpretation} {g : GrammarRule}
    (ok : production e i = some g) (σ : Assignment i.before.arity m) :
    g.label = i.source.label ∧ g.params.length = i.before.arity ∧
    shape e (subst σ i.before.result) = some (.base g.category) ∧
    ∀ j : Fin i.before.arity, shape e (subst σ (i.before.arguments.lookup j.rev)) =
      (g.params.map TermParam.typeExpr)[j.val]? := by
  unfold production at ok
  cases h : shape e i.before.result with
  | none => simp [h] at ok
  | some t =>
    rw [h] at ok
    cases t with
    | base cat =>
      simp only [guard,bind,pure,Option.bind_some,Option.bind_eq_some_iff] at ok
      obtain ⟨ts,atTypes,_,len,hg⟩ := ok
      have size : i.source.fields.length = ts.length := by split at len <;> first | assumption | contradiction
      cases hg
      obtain ⟨length,fields⟩ := parameter_subst e atTypes σ
      refine ⟨rfl,?_,shape_subst e h σ,?_⟩
      · simp only [List.length_zipWith,size,min_self,length]
      · simpa only [parameter_types _ _ size] using fields
    | _ => contradiction

#print axioms shape_subst
#print axioms production_subst


def profile (g : GrammarRule) := (g.label, g.category, g.params.map TermParam.typeExpr)

def fields (i : ConstructorNames.Interpretation) :=
  i.source.available && i.source.kind == .operation

variable (l : LanguageDef.Source)

/-- Ordinary constructor declarations keep their own parameter groups,
concrete notation and laws. A declaration supplied by the dependent
registry alone has the same argument order as its spelling there. -/
def add (i : ConstructorNames.Interpretation) : Decode (Option GrammarRule) := do
  let some g := production e i
    | throw s!"{i.source.label} has no uniform grammatical category"
  match l.terms.find? (fun p => p.label == g.label) with
  | none => return some g
  | some p =>
    unless profile p = profile g do
      throw s!"the argument categories of {g.label} disagree with its telescope"
    return none

def families :=
  (ConstructorNames.labels (e.view.map (·.source)) .family).filterMap fun name =>
    if name ∈ l.typeNames then none else some (TypeDecl.plain name)

def complete : Decode LanguageDef.Source := do
  let gs ← (e.view.filter fields).mapM (add e l)
  return {l with types := l.types ++ families e l, terms := l.terms ++ gs.filterMap id}

theorem completed {q} (ok : complete e l = .ok q) :
    ∃ gs, List.Forall₂ (fun i a => add e l i = .ok a) (e.view.filter fields) gs ∧
      q = {l with types := l.types ++ families e l, terms := l.terms ++ gs.filterMap id} := by
  unfold complete at ok
  cases h : (e.view.filter fields).mapM (add e l) with
  | error msg => simp [h,bind,Except.bind] at ok
  | ok gs =>
    refine ⟨gs,Mettapedia.Data.List.mapM_success_forall₂ _ _ _ h,?_⟩
    simpa only [h,bind,pure,Except.bind,Except.pure,Except.ok.injEq] using ok.symm

theorem included {q} (ok : complete e l = .ok q) :
    l.types <+: q.types ∧ l.terms <+: q.terms ∧ l.equations = q.equations ∧
      l.rewrites = q.rewrites := by
  obtain ⟨_,_,rfl⟩ := completed e l ok
  exact ⟨⟨_,rfl⟩,⟨_,rfl⟩,rfl,rfl⟩

theorem operation {q} (ok : complete e l = .ok q) {i : ConstructorNames.Interpretation}
    (mem : i ∈ e.view) (used : fields i) :
    ∃ p ∈ q.terms, ∃ g, production e i = some g ∧ profile p = profile g := by
  obtain ⟨gs,h,rfl⟩ := completed e l ok
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp (List.mem_filter.mpr ⟨mem,used⟩)
  obtain ⟨same,each⟩ := List.forall₂_iff_get.mp h
  have atSlot := each j.val j.isLt (j.isLt.trans_eq same)
  simp only [Fin.eta] at atSlot
  unfold add at atSlot
  split at atSlot
  · rename_i g read
    split at atSlot
    · have eq := Except.ok.inj atSlot
      refine ⟨g,List.mem_append_right l.terms ?_,g,read,rfl⟩
      exact List.mem_filterMap.mpr ⟨_,List.get_mem gs _,eq.symm⟩
    · rename_i p found
      split at atSlot
      · exact ⟨p,List.mem_append_left _ (List.mem_of_find?_eq_some found),g,read,by assumption⟩
      · contradiction
  · contradiction

#print axioms completed
#print axioms operation


/-- The parameter used at a structural occurrence is the shape of the
actual substituted domain in the dependent declaration. The field
checks and result spine are those of this very application. -/
theorem Formed.declared {L : Language} {q : LanguageDef.Source} {Γ : Context n} {a : Term n}
    {f : String} {xs : List Pattern} {i : ConstructorNames.Interpretation}
    (ok : complete L.entry l = .ok q)
    (formed : DependentJudgments.Formed L)
    (x : Formed L.entry Γ (.apply f xs) a)
    (ordinary : f ≠ Pattern.evalHead)
    (named : ConstructorNames.lookup L.entry.view .operation f = some i) :
    ∃ p ∈ q.terms, p.label = f ∧ p.params.length = i.before.arity ∧
    ∃ σ : Assignment i.before.arity n,
      readTelescope L.entry (fun _ => none) i.before.arguments Fin.elim0 xs = some (forward σ) ∧
      FormationSensitive.CtxMor (rules L.entry) i.before.arguments Γ σ ∧
      x.value = ConstructorNames.apply i σ ∧
      FormationSensitive.DeclarationSpine (rules L.entry) Γ x.value (subst σ i.before.result) ∧
      shape L.entry (subst σ i.before.result) = some (.base p.category) ∧
      ∀ j : Fin i.before.arity, shape L.entry (subst σ (i.before.arguments.lookup j.rev)) =
        (p.params.map TermParam.typeExpr)[j.val]? := by
  obtain ⟨hit,active,op,label⟩ := ConstructorNames.available named
  obtain ⟨p,mem,g,pg,equal⟩ := operation _ _ ok hit (by simp [Objects.fields,active,op])
  obtain ⟨σ,args,mor,value,typed⟩ := x.application formed (i := i)
    (by simp [head,ordinary,constructor,named])
  obtain ⟨nm,arity,out,ps⟩ := production_subst _ pg σ
  obtain ⟨same,cat,types⟩ : p.label = g.label ∧ p.category = g.category ∧
      p.params.map TermParam.typeExpr = g.params.map TermParam.typeExpr := by
    simpa only [profile,Prod.mk.injEq] using equal
  have length := congrArg List.length types
  simp only [List.length_map] at length
  exact ⟨p,mem,same.trans (nm.trans label),length.trans arity,σ,args,mor,value,typed,
    by rw [cat]; exact out,fun j => by rw [types]; exact ps j⟩

#print axioms Formed.declared

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Objects
