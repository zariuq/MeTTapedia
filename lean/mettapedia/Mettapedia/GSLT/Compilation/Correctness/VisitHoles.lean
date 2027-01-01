module

public import Mettapedia.GSLT.Compilation.Correctness.VisitMaps
public import Mettapedia.GSLT.LanguageDef.FormationFibred.AuthoredLanguages

/-!
# Reading holes in open, typed terms

An application cites a declaration that types its actual arguments.
The selected parameter determines the hole, retaining the names that
open a binding port. Direct collections and declared bare carriers
can give different readings of a single collection. A cut moreover
requires a self-sorted flattening algebra with the selected unit.

Renaming and identification transport all these readings using the
action on the grammar. No search order on declarations is involved.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Holes

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open WellSorted (HasType ArgumentsHaveTypes ElementsHaveType FreeTypeContext UsesBareCollection
  usesBareCollection_mapGrammarRule_iff parameterType?_mapTermParam)
open FormationFibred.Authored (binderSorts arrowParts_eq_some multiArrowParts_eq_some)
open NamedFreeContext (extend)
open EquationSemantics (AlgebraRule)
open ContextualReduction (Judgment)
open SchematicTransport (Terms)

def application (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
    (c : String) (xs : List Pattern) (n : Nat) (p : TermParam) :=
  ∃ r ∈ l.terms, r.label = c ∧ t = .base r.category ∧ ¬UsesBareCollection r ∧
    ArgumentsHaveTypes l i.free i.ambient xs r.params ∧ r.params[n]? = some p

def argument (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
    (c : String) (xs : List Pattern) (n : Nat) (a : TypeExpr) :=
  ∃ name, application l i t c xs n (.simple name a)

def port (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
    (c : String) (xs : List Pattern) (n : Nat) (d a : TypeExpr) :=
  ∃ p, application l i t c xs n p ∧ binderSorts p = some (d,a)

def element (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
    (k : CollType) (xs : List Pattern) (a : TypeExpr) :=
  ElementsHaveType l i.free i.ambient xs a ∧
    (t = .collection k a ∨ ∃ r ∈ l.terms, t = .base r.category ∧
      ∃ name, r.bareParams = [.simple name (.collection k a)])

def group (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
    (k : CollType) (xs : List Pattern) (unit : Option String) :=
  ∃ r alg, AlgebraRule l r k alg ∧ alg.flatten = true ∧ alg.unit = unit ∧
    t = .base r.category ∧ (∃ name, r.bareParams = [.simple name (.collection k t)]) ∧
    ElementsHaveType l i.free i.ambient xs t

def inner (i : Judgment) (a b : TypeExpr) : Judgment :=
  ⟨i.free,i.ambient,a,b⟩

def opened (i : Judgment) (d a b : TypeExpr) (names : List String) : Judgment :=
  ⟨extend i.free (names.map fun x => (x,d)),i.ambient,a,b⟩

variable (s : LanguageDefSymbolMap)

theorem sorted {p : TermParam} {a b} (ok : binderSorts p = some (a,b)) :
    binderSorts (mapTermParam s p) = some (mapTypeExpr s a,mapTypeExpr s b) := by
  cases p with
  | simple => contradiction
  | abstractionNamed u v t =>
    have h := parameterType?_mapTermParam s (.abstractionNamed u v t)
    rw [arrowParts_eq_some ok] at h
    change FormationFibred.Authored.arrowParts _ = _
    erw [h]
    rfl
  | multiAbstractionNamed us v t =>
    have h := parameterType?_mapTermParam s (.multiAbstractionNamed us v t)
    rw [multiArrowParts_eq_some ok] at h
    change FormationFibred.Authored.multiArrowParts _ = _
    erw [h]
    rfl

theorem extended (F : FreeTypeContext) (d : TypeExpr) (names : List String) :
    (extend F (names.map fun x => (x,d))).map s =
      extend (F.map s) (names.map fun x => (x,mapTypeExpr s d)) := by
  funext x
  induction names with
  | nil => rfl
  | cons y ys ih =>
    by_cases h : y = x
    · simp [FreeTypeContext.map,extend,FreeTypeContext.ofList,h]
    · simpa only [FreeTypeContext.map,extend,List.map_cons,FreeTypeContext.ofList,ite_eq_right h] using ih

variable {A B : Stage} (f : SymbolMap A B) {i : Judgment}
  {t a b d : TypeExpr} {c : String} {xs : List Pattern} {n : Nat} {k : CollType}

theorem maps_application {p} (h : application A.definition i t c xs n p) :
    application B.definition (f.question i) (mapTypeExpr f.presentation.symbols t)
      (f.presentation.symbols.constructor c) (xs.map f.term) n (mapTermParam f.presentation.symbols p) := by
  obtain ⟨r,incl,rfl,rfl,normal,typed,atArg⟩ := h
  exact ⟨_,f.presentation.terms _ incl,rfl,rfl,
    fun bare => normal ((usesBareCollection_mapGrammarRule_iff _ _).mp bare),
    f.presentation.terms.typedArgs typed,by rw [mapGrammarRule,List.getElem?_map,atArg];rfl⟩

theorem maps_argument (h : argument A.definition i t c xs n a) :
    argument B.definition (f.question i) (mapTypeExpr f.presentation.symbols t)
      (f.presentation.symbols.constructor c) (xs.map f.term) n (mapTypeExpr f.presentation.symbols a) := by
  obtain ⟨name,ok⟩ := h
  exact ⟨name,maps_application f ok⟩

theorem maps_port (h : port A.definition i t c xs n d a) :
    port B.definition (f.question i) (mapTypeExpr f.presentation.symbols t)
      (f.presentation.symbols.constructor c) (xs.map f.term) n
      (mapTypeExpr f.presentation.symbols d) (mapTypeExpr f.presentation.symbols a) := by
  obtain ⟨p,ok,bind⟩ := h
  exact ⟨_,maps_application f ok,sorted _ bind⟩

theorem maps_element (h : element A.definition i t k xs a) :
    element B.definition (f.question i) (mapTypeExpr f.presentation.symbols t)
      k (xs.map f.term) (mapTypeExpr f.presentation.symbols a) := by
  refine ⟨f.presentation.terms.typedElems h.1,?_⟩
  rcases h.2 with rfl | ⟨r,incl,rfl,name,shape⟩
  · exact .inl rfl
  · exact .inr ⟨_,f.presentation.terms _ incl,rfl,name,by rw [bareParams_mapGrammarRule,shape];rfl⟩

theorem maps_group {unit} (h : group A.definition i t k xs unit) :
    group B.definition (f.question i) (mapTypeExpr f.presentation.symbols t)
      k (xs.map f.term) (unit.map f.presentation.symbols.constructor) := by
  obtain ⟨r,alg,law,flatten,rfl,rfl,⟨name,shape⟩,typed⟩ := h
  exact ⟨_,_,f.presentation.terms.algebra law,flatten,rfl,rfl,
    ⟨name,by rw [bareParams_mapGrammarRule,shape];rfl⟩,f.presentation.terms.typedElems typed⟩

theorem opening (i : Judgment) (d a b : TypeExpr) :
    f.question ∘ opened i d a b = opened (f.question i)
      (mapTypeExpr f.presentation.symbols d) (mapTypeExpr f.presentation.symbols a)
      (mapTypeExpr f.presentation.symbols b) := by
  funext xs
  simp only [Function.comp_apply,SymbolMap.question,opened,extended]

#print axioms maps_port
#print axioms opening
#print axioms maps_group

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Holes
