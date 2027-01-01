module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionOperationControls

/-!
# Recovering a filling of a flattened set

For a fixed prefix and suffix, the possible results of filling a set
context are precisely its fixed points, up to compiled conversion.
The declaration determines the operation, including when two set
constructors have the same element and result types.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SetFillings

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open BinderProjection
open DerivedContexts (OneHoleContext)

section General

variable {l : LanguageDef.Source} {r : GrammarRule} {a : CollectionAlgebra}
  {Γ : List TypeExpr} {xs ys : List Pattern} {x : Pattern}
  (env : Engine.RelationEnv) (decl : AlgebraRule l r .hashSet a)

private theorem elements (typed : ∀ t ∈ xs, HasType l .empty Γ t (.base r.category)) :
    ElementsHaveType l .empty Γ xs (.base r.category) := by
  induction xs with
  | nil => exact .nil _ _
  | cons _ _ ih => exact .cons (typed _ (.head _)) (ih fun t h => typed t (.tail _ h))

include decl

private theorem carrier (typed : ∀ t ∈ xs, HasType l .empty Γ t (.base r.category)) :
    CollectionTypedAt l r .hashSet xs := by
  obtain ⟨name,params⟩ := decl.selfSorted
  exact ⟨_,by rw [params]; exact List.mem_cons_self,_,.here,.empty,Γ,.collection (elements typed)⟩

private theorem permute (p : xs.Perm ys)
    (typed : ∀ t ∈ xs, HasType l .empty Γ t (.base r.category)) :
    (congruence env l).r (.collection .hashSet xs none) (.collection .hashSet ys none) :=
  (least_congruence env l).1.2 _ _ (.apply .hole (.inl (.setPerm decl.authored (carrier decl typed) p)))

private theorem absorb (sub : xs ⊆ ys)
    (typed : ∀ t ∈ ys, HasType l .empty Γ t (.base r.category)) :
    (congruence env l).r (.collection .hashSet (xs ++ ys) none) (.collection .hashSet ys none) := by
  induction xs with
  | nil => exact (congruence env l).iseqv.refl _
  | cons x xs ih =>
    have tail : xs ⊆ ys := fun _ h => sub (.tail _ h)
    have mem : x ∈ xs ++ ys := List.mem_append_right _ (sub (.head _))
    obtain ⟨u,v,e⟩ := List.append_of_mem mem
    have p : (xs ++ ys).Perm (x :: (u ++ v)) := by rw [e]; exact List.perm_middle
    have ok : ∀ t ∈ x :: (xs ++ ys), HasType l .empty Γ t (.base r.category) := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | inTail
      · exact typed t (sub (.head _))
      · exact typed t ((List.mem_append.mp inTail).elim (fun h => tail h) id)
    have moved := p.cons x
    have eq := (congruence env l).iseqv
    refine eq.trans (permute env decl moved ok) (eq.trans ?_ (eq.trans (eq.symm
      (permute env decl p fun t h => ok t (.tail _ h))) (ih tail)))
    exact (least_congruence env l).1.2 _ _ (.apply .hole (.inl
      (.setDedup decl.authored (carrier decl fun t h => ok t (moved.mem_iff.mpr h)))))

/-- Writing the result into the same hole leaves it unchanged. -/
theorem idempotent (flat : a.flatten = true) (pre post : List Pattern)
    (typed : ∀ t ∈ pre ++ x :: post, HasType l .empty Γ t (.base r.category)) :
    let E := fun y => collectionValue r .hashSet (pre ++ y :: post)
    (congruence env l).r (E (E x)) (E x) := by
  let row := pre ++ x :: post
  have sub : pre ++ post ⊆ row := by
    intro t h
    simpa [row] using (List.mem_append.mp h).imp id (fun e => Or.inr e : t ∈ post → t = x ∨ t ∈ post)
  have p : (pre ++ row ++ post).Perm ((pre ++ post) ++ row) := by
    rw [List.append_assoc pre row post,List.append_assoc pre post row]
    exact List.Perm.append_left _ List.perm_append_comm
  have ok : ∀ t ∈ pre ++ row ++ post, HasType l .empty Γ t (.base r.category) :=
    fun t h => typed t ((List.mem_append.mp (p.mem_iff.mp h)).elim (fun h => sub h) id)
  have law := derivedInstance_of_sorted (SortedDerivedInstance.flatten
    (pre := pre) (inner := row) (post := post) decl flat (elements ok))
  refine (congruence env l).iseqv.trans ((least_congruence env l).1.2 _ _
    (.apply .hole (.inl law))) ?_
  have eq := (congruence env l).iseqv.trans (permute env decl p ok) (absorb env decl sub typed)
  cases mode : r.collectionRepresentation with
  | bare => simpa only [OneHoleContext.fill,collectionValue,mode,row] using eq
  | wrapped =>
    simpa only [OneHoleContext.fill,collectionValue,mode,row,List.nil_append] using
      fill env l (.apply r.label [] .hole []) eq

/-- This characterizes the collection context alone. A rule can impose
further requirements on the filling through its pattern or premises. -/
theorem exists_iff (flat : a.flatten = true) (pre post : List Pattern) (result : Pattern)
    (fixed : ∀ t ∈ pre ++ post, HasType l .empty Γ t (.base r.category))
    (formed : HasType l .empty Γ result (.base r.category)) :
    let E := fun y => collectionValue r .hashSet (pre ++ y :: post)
    let eq := converts (ScopedContexts.compile env l)
    (∃ y, HasType l .empty Γ y (.base r.category) ∧ eq (E y) result) ↔ eq (E result) result := by
  intro E eq
  refine ⟨?_,fun same => ⟨result,formed,same⟩⟩
  rintro ⟨y,hy,hit⟩
  have typed : ∀ t ∈ pre ++ y :: post, HasType l .empty Γ t (.base r.category) := by
    intro t ht
    simp only [List.mem_append,List.mem_cons] at ht
    rcases ht with left | rfl | right
    · exact fixed t (List.mem_append_left _ left)
    · exact hy
    · exact fixed t (List.mem_append_right _ right)
  have h := (conversion_iff env l _ _).mp hit
  have ec : (congruence env l).r (E (E y)) (E result) := by
    let ctx := OneHoleContext.collection .hashSet pre .hole post none
    cases mode : r.collectionRepresentation with
    | bare => simpa [E,collectionValue,mode,ctx,OneHoleContext.fill] using fill env l ctx h
    | wrapped =>
      simpa [E,collectionValue,mode,ctx,OneHoleContext.fill] using
        fill env l (.apply r.label [] ctx []) h
  have same := (congruence env l).iseqv
  exact (conversion_iff env l _ _).mpr
    (same.trans (same.symm ec) (same.trans (idempotent env decl flat pre post typed) h))

#print axioms idempotent
#print axioms exists_iff

end General

open CollectionOperations

/-- Two operations have different units at exactly the same sort. The
first can be inserted in Group without changing Zero. Fixing the other
one in that position makes Zero impossible, whatever fills the hole. -/
theorem distinguish :
    let canFill := fun t => ∃ y, HasType (theory .hashSet) .empty [] y (.base "Item") ∧
      convertsHere .hashSet (anyOf .hashSet [t,y]) zero
    canFill zero ∧ ¬canFill one := by
  let k := CollType.hashSet
  have z := (disjunction k).unit_hasType (unit := "Zero") rfl []
  have o := (conjunction k).unit_hasType (unit := "One") rfl []
  have single : convertsHere k (anyOf k [zero]) zero :=
    included k (derivedInstance_of_sorted (.singleton (disjunction k) rfl z))
  have eq := (congruence .empty (theory k)).iseqv
  have bridge := conversion_iff .empty (theory k)
  have last := (bridge _ _).mp single
  refine ⟨⟨zero,z,(bridge _ _).mpr (eq.trans ((bridge _ _).mp (only_own_unit k).1) last)⟩,?_⟩
  intro hit
  have fixed : ∀ t ∈ [one] ++ ([] : List Pattern), HasType (theory k) .empty [] t (.base "Item") := by
    intro t h
    obtain rfl : t = one := by simpa using h
    exact o
  have impossible := (exists_iff .empty (disjunction k) rfl [one] [] zero fixed z).mp hit
  exact (only_own_unit k).2 ((bridge _ _).mpr (eq.trans ((bridge _ _).mp impossible) (eq.symm last)))

#print axioms distinguish

end Mettapedia.GSLT.Compilation.Correctness.SetFillings
