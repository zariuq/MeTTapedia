module

public import Mettapedia.GSLT.Control.InterpretedSignatures
public import Mettapedia.GSLT.LanguageDef.EquationSemantics

/-!
# Collection equations through an operation expression

A carried element can have an arbitrary interpreted constructor at
its head. Permutation and idempotence use the type at the actual
parameter that licenses the collection. Flattening, singleton and
unit laws use the corresponding algebra declaration. The operation
used as a unit must keep that role in the target.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Typing

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.WellSorted
open LanguageDef.EquationSemantics (AlgebraRule SortedAt DerivedInstance collectionValue)
open ContextSubstitution (substitute substituteList_eq_map)

def parameter (k : Syntax.LanguageDef.Source) (p : TermParam) :=
  if p.typeExpr.mentionsCollection .hashBag || p.typeExpr.mentionsCollection .hashSet then
    k.terms.any fun s => s.params.any fun q => decide (q.typeExpr = p.typeExpr)
  else true

def unitAt (f : Action) (k : Syntax.LanguageDef.Source) (r : GrammarRule) (u : String) : Bool :=
  decide (term f (.apply u []) = .apply u []) &&
  k.terms.any fun s => decide (s.label = u ∧ s.category = r.category ∧ s.params = [])

/-- The diagram for a unary carrier commutes on its formal argument.
A structural payload has no head to rename. A named operation may
change its name, provided its image acts on that same payload. -/
def carriesOperation (f : Action) (r s : GrammarRule) : Bool :=
  match r.collectionRepresentation, s.collectionRepresentation with
  | .bare, .bare => true
  | .wrapped, .wrapped => decide (expression f r = .apply s.label [.bvar 0])
  | _, _ => false

def retained (f : Action) (k : Syntax.LanguageDef.Source) (r : GrammarRule) (a : CollectionAlgebra) : Bool :=
  (k.terms.any fun s => carriesOperation f r s && decide
    (s.category = r.category ∧ s.params = r.params ∧ s.algebra? = some a)) &&
  a.unit.all (unitAt f k r)

def carriers (l k : Syntax.LanguageDef.Source) (f : Action) :=
  l.terms.all fun r => r.params.all (parameter k) && r.algebra?.all (retained f k r)

variable {l k : Syntax.LanguageDef.Source} {f : Action} {r : GrammarRule}
    {ct : CollType} {xs : List Pattern} {a : CollectionAlgebra}

theorem inherited (ok : signature l k f) (law : carriers l k f) (declared : r ∈ l.terms)
    (kind : ct = .hashBag ∨ ct = .hashSet) (sort : CollectionTypedAt l r ct xs) :
    ∃ s ∈ k.terms, CollectionTypedAt k s ct (xs.map (term f)) := by
  obtain ⟨p,atP,typ,seen,free,Γ,judgment⟩ := sort
  have yes := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp law r declared)).1 p atP
  have present : (p.typeExpr.mentionsCollection .hashBag ||
      p.typeExpr.mentionsCollection .hashSet) = true := by
    rcases kind with rfl|rfl
    · exact Bool.or_eq_true_iff.mpr (.inl seen.mentions)
    · exact Bool.or_eq_true_iff.mpr (.inr seen.mentions)
  rw [parameter,ite_eq_left present] at yes
  obtain ⟨s,has,atSort⟩ := List.any_eq_true.mp yes
  obtain ⟨q,atQ,same⟩ := List.any_eq_true.mp atSort
  refine ⟨s,has,q,atQ,typ,?_,free,Γ,?_⟩
  · rw [of_decide_eq_true same]; exact seen
  · simpa only [term,args] using typed ok judgment

theorem unit (yes : a.unit.all (unitAt f k r)) {u : String} (named : a.unit = some u) :
    term f (.apply u []) = .apply u [] ∧
      ∃ s ∈ k.terms, s.label = u ∧ s.category = r.category ∧ s.params = [] := by
  simpa only [named,Option.all_some,unitAt,Bool.and_eq_true,List.any_eq_true,decide_eq_true_eq] using yes

theorem operation {s : GrammarRule} (h : AlgebraRule l r ct a)
    (carried : carriesOperation f r s) (elements : List Pattern) :
    term f (collectionValue r ct elements) = collectionValue s ct (elements.map (term f)) := by
  obtain ⟨_, shape⟩ := h.selfSorted
  cases src : r.collectionRepresentation <;> cases dst : s.collectionRepresentation <;>
    simp only [carriesOperation,src,dst,decide_eq_true_eq] at carried
  · simp [collectionValue,src,dst,term,args]
  · contradiction
  · contradiction
  · simp only [collectionValue,src,dst,term,args,List.map_cons,List.map_nil]
    rw [application _ r _ (by simp [shape]),carried]
    simp [substitute,substituteList_eq_map,slots]

theorem structureAt (law : carriers l k f) (h : AlgebraRule l r ct a) :
    ∃ s, AlgebraRule k s ct a ∧ s.category = r.category ∧ carriesOperation f r s ∧
      ∀ u, a.unit = some u → term f (.apply u []) = .apply u [] := by
  have yes := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp law r h.authored)).2
  rw [h.declared,Option.all_some,retained] at yes
  obtain ⟨R,units⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨s,member,test⟩ := List.any_eq_true.mp R
  obtain ⟨image,test⟩ := Bool.and_eq_true_iff.mp test
  obtain ⟨category,params,declared⟩ := of_decide_eq_true test
  refine ⟨s,⟨member,declared,?_,?_⟩,category,image,fun _ named => (unit units named).1⟩
  · rw [category,params]
    exact h.selfSorted
  · intro u found
    rw [category]
    exact (unit units found).2

theorem sorted (ok : signature l k f) {x : Pattern} {c : String} (h : SortedAt l x c) :
    SortedAt k (term f x) c := by
  obtain ⟨F,Γ,h⟩ := h
  exact ⟨F,Γ,typed ok h⟩

theorem structural (ok : signature l k f) (law : carriers l k f) {x y : Pattern}
    (h : DerivedInstance l x y) : DerivedInstance k (term f x) (term f y) := by
  refine h.map (term f) (by intros; simp only [term,args]) (inherited ok law) ?_
  intro r ct a algebra
  obtain ⟨s,declared,category,image,units⟩ := structureAt law algebra
  refine ⟨s,a,declared,id,fun u present => ⟨u,present,units u present⟩,
    operation algebra image,fun x t => ?_⟩
  rw [category]
  exact sorted ok t

#print axioms operation
#print axioms structureAt
#print axioms structural

end Mettapedia.GSLT.Control.OperatorTemplates.Typing
