module

public import Mettapedia.GSLT.Compilation.Correctness.NamedCongruence
public import Mettapedia.GSLT.Compilation.Correctness.CollectionSearch
public import Mettapedia.GSLT.LanguageDef.SortedEquationInstance

/-!
# Two operations with the same argument type and result type

Group is disjunction and More is conjunction in a separating model.
Both are commutative and idempotent, so even the laws of a set cannot
distinguish their payloads. Their units and their nested applications
do distinguish the operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionOperations

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.EquationSemantics
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm
open BinderProjection

def constant (label : String) : GrammarRule where
  label := label
  category := "Item"
  params := []
  syntaxPattern := []

def operation (k : CollType) (label unit : String) : GrammarRule where
  label := label
  category := "Item"
  params := [.simple "items" (.collection k (.base "Item"))]
  syntaxPattern := [.nonTerminal "items"]
  collectionRepresentation := .wrapped
  algebra? := some { flatten := true, unit := some unit }

def group (k : CollType) := operation k "Group" "Zero"
def more (k : CollType) := operation k "More" "One"

def theory (k : CollType) := LanguageDef.Source.ofRows "Booleans" [.plain "Item"]
  [group k, more k, constant "Zero", constant "One"] [] []

def zero : Pattern := .apply "Zero" []
def one : Pattern := .apply "One" []
def anyOf (k : CollType) := collectionValue (group k) k
def allOf (k : CollType) := collectionValue (more k) k

variable (k : CollType)

theorem valid : (theory k).validate = [] := by cases k <;> decide +kernel

theorem disjunction : AlgebraRule (theory k) (group k) k { flatten := true, unit := some "Zero" } where
  authored := List.mem_cons_self
  declared := rfl
  selfSorted := ⟨_,rfl⟩
  unitAuthored u h := by
    obtain rfl : "Zero" = u := Option.some.inj h
    exact ⟨constant _,.tail _ (.tail _ (.head _)),rfl,rfl,rfl⟩

theorem conjunction : AlgebraRule (theory k) (more k) k { flatten := true, unit := some "One" } where
  authored := .tail _ (.head _)
  declared := rfl
  selfSorted := ⟨_,rfl⟩
  unitAuthored u h := by
    obtain rfl : "One" = u := Option.some.inj h
    exact ⟨constant _,.tail _ (.tail _ (.tail _ (.head _))),rfl,rfl,rfl⟩

theorem nested :
    SortedDerivedInstance (theory k) [] (.base "Item")
      (anyOf k [zero,anyOf k [zero,one]]) (anyOf k [zero,zero,one]) :=
  .flatten (pre := [zero]) (inner := [zero,one]) (post := []) (disjunction k) rfl
    (.cons ((disjunction k).unit_hasType (unit := "Zero") rfl _)
      (.cons ((disjunction k).unit_hasType (unit := "Zero") rfl _)
        (.cons ((conjunction k).unit_hasType (unit := "One") rfl _) (.nil _ _))))

theorem found :
    ∃ n, ∀ b ≥ n, (anyOf k [zero,anyOf k [zero,one]], anyOf k [zero,zero,one]) ∈
      CollectionSearch.instances (theory k) b :=
  (CollectionSearch.covers _).complete _ (derivedInstance_of_sorted (nested k))

theorem units :
    DerivedInstance (theory k) (anyOf k []) zero ∧
    DerivedInstance (theory k) (allOf k []) one :=
  ⟨derivedInstance_of_sorted (.emptyUnit (bound := []) (disjunction k) rfl),
   derivedInstance_of_sorted (.emptyUnit (bound := []) (conjunction k) rfl)⟩

/-- A normalizer which only visits the contents of a wrapped bag cannot
decide its singleton law, even when there is just one operation. -/
theorem wrapped_singleton :
    ∃ l : LanguageDef.Source, BagTheory l (group .hashBag) (some "Zero") ∧
      DerivedInstance l (anyOf .hashBag [one]) one ∧
      normalForm (some "Zero") (anyOf .hashBag [one]) ≠ normalForm (some "Zero") one := by
  let l := LanguageDef.Source.ofRows "Join" [.plain "Item"] [group .hashBag, constant "Zero", constant "One"] [] []
  have laws : BagTheory l (group .hashBag) (some "Zero") := bagTheory_of_check (by decide +kernel)
  refine ⟨l,laws,derivedInstance_of_sorted (.singleton (bound := []) laws.bagAlgebraRule rfl ?_),?_⟩
  · exact .constructor (rule := constant "One") (.tail _ (.tail _ (.head _)))
      (by simp [UsesBareCollection,GrammarRule.bareParams,constant]) .nil
  · decide +kernel

/-! A collection carries both summaries until the head selects one of them. -/

private abbrev Summary := Bool × Bool
private def combine (x y : Summary) : Summary := (x.1 || y.1, x.2 && y.2)
private def select (head : String) (s : Summary) : Bool :=
  if head = "Group" then s.1 else if head = "More" then s.2 else head == "One"

mutual
private def value : Pattern → Summary
  | .collection _ xs _ => fold xs
  | .apply op xs => (select op (fold xs), select op (fold xs))
  | _ => (false,false)

private def fold : List Pattern → Summary
  | [] => (false,true)
  | x :: xs => combine (value x) (fold xs)
end

private theorem append (xs ys : List Pattern) : fold (xs ++ ys) = combine (fold xs) (fold ys) := by
  induction xs <;> simp_all [fold,combine,Bool.or_assoc,Bool.and_assoc]

private theorem perm {xs ys : List Pattern} (p : xs.Perm ys) : fold xs = fold ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [fold,ih]
  | swap x y xs => simp only [fold,combine,Bool.or_left_comm,Bool.and_left_comm]
  | trans _ _ left right => exact left.trans right

private theorem no_bare {r : GrammarRule} (h : r ∈ (theory k).terms) : r.bareParams = [] := by
  change r ∈ [group k,more k,constant "Zero",constant "One"] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;> rfl

private theorem scalar {x : Pattern} {ty : String} (t : SortedAt (theory k) x ty) :
    (value x).1 = (value x).2 := by
  obtain ⟨env,scope,typed⟩ := t
  cases x <;> try rfl
  obtain ⟨_,bad,_⟩ | ⟨r,_,_,declared,shape,-⟩ := hasType_collection_inversion typed
  · cases bad
  · rw [no_bare k declared] at shape
    cases shape

private theorem labels {r j a} (law : AlgebraRule (theory k) r j a) :
    (r = group k ∧ j = k ∧ a = { flatten := true, unit := some "Zero" }) ∨
    (r = more k ∧ j = k ∧ a = { flatten := true, unit := some "One" }) := by
  have decl := law.declared
  have h : r ∈ [group k,more k,constant "Zero",constant "One"] := law.authored
  obtain ⟨x,shape⟩ := law.selfSorted
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [operation,group,more,constant] at shape decl
  · exact .inl ⟨rfl,shape.2.symm,decl.symm⟩
  · exact .inr ⟨rfl,shape.2.symm,decl.symm⟩

private theorem derived {x y : Pattern} (law : DerivedInstance (theory k) x y) :
    value x = value y := by
  cases law with
  | bagPerm _ _ p | setPerm _ _ p => exact perm p
  | setDedup _ _ => simp [value,fold,combine]
  | flatten h _ _ =>
    rcases labels k h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [collectionValue,group,more,operation,value,fold,append,combine,select]
  | @singleton r j a x h _ t =>
    obtain ⟨env,scope,input⟩ := t
    have elements := h.value_elements (valid k) (fun _ => collectionChoiceDeterministic_of_check
      (by cases k <;> decide +kernel)) input
    have same := scalar k (x := y) (ty := r.category)
      ⟨env,scope,elementsHaveType_iff.mp elements _ List.mem_cons_self⟩
    rcases labels k h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      apply Prod.ext <;> simp [collectionValue,group,more,operation,value,fold,combine,select,same]
  | unitElim h u _ | emptyUnit h u _ =>
    rcases labels k h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      cases u <;> simp [collectionValue,group,more,operation,value,fold,append,combine,select]


private theorem context (c : DerivedContexts.OneHoleContext) {x y : Pattern} (h : value x = value y) :
    value (c.fill x) = value (c.fill y) := by
  induction c <;> simp_all [DerivedContexts.OneHoleContext.fill,value,fold,append]

mutual
private theorem erased : ∀ p : Pattern, value p.eraseBinderMetadata = value p
  | .apply op xs => by simp only [Pattern.eraseBinderMetadata,value,erased_list]
  | .collection k xs rest => by simp only [Pattern.eraseBinderMetadata,value,erased_list]
  | .bvar _ | .fvar _ | .lambda _ _ | .multiLambda _ _ _ | .subst _ _ => rfl

private theorem erased_list : ∀ xs : List Pattern,
    fold (Pattern.eraseBinderMetadataList xs) = fold xs
  | [] => rfl
  | x :: xs => by simp only [Pattern.eraseBinderMetadataList,fold,erased,erased_list xs]
end

private theorem invariant :
    congruence Engine.RelationEnv.empty (theory k) ≤ Setoid.ker value := by
  apply (least_congruence _ _).2
  constructor
  · intro x y h
    change x.AlphaEquiv y at h
    exact (erased x).symm.trans ((congrArg value h).trans (erased y))
  · intro x y edge
    cases edge with
    | apply c arg =>
      obtain law | ⟨e,impossible,_⟩ := arg
      · exact context c (derived k law)
      · cases impossible

def convertsHere (x y : Pattern) :=
  converts (ScopedContexts.compile Engine.RelationEnv.empty (theory k)) x y

theorem included {x y : Pattern} (h : DerivedInstance (theory k) x y) : convertsHere k x y :=
  (conversion_iff ..).mpr ((least_congruence _ _).1.2 _ _ (.apply .hole (.inl h)))

private theorem observed {x y : Pattern} (h : convertsHere k x y) : value x = value y :=
  invariant k ((conversion_iff ..).mp h)

/-- Even a path through arbitrary contexts and alpha-equivalent spellings
cannot flatten a More operand inside Group. -/
theorem different_operations :
    convertsHere k (anyOf k [zero,anyOf k [zero,one]]) (anyOf k [zero,zero,one]) ∧
    ¬ convertsHere k (anyOf k [zero,allOf k [zero,one]]) (anyOf k [zero,zero,one]) := by
  refine ⟨included k (derivedInstance_of_sorted (nested k)), fun h => ?_⟩
  exact Bool.false_ne_true (congrArg Prod.fst (observed k h))

/-- The empty payload admits three distinct readings. -/
theorem empty_readings :
    convertsHere k (anyOf k []) zero ∧ convertsHere k (allOf k []) one ∧
    ¬ convertsHere k (anyOf k []) (allOf k []) ∧
    ¬ convertsHere k (.collection k [] none) zero ∧
    ¬ convertsHere k (.collection k [] none) one := by
  refine ⟨included k (units k).1, included k (units k).2, ?_, ?_, ?_⟩
  · exact fun h => Bool.false_ne_true (congrArg Prod.fst (observed k h))
  · exact fun h => Bool.false_ne_true (congrArg Prod.snd (observed k h).symm)
  · exact fun h => Bool.false_ne_true (congrArg Prod.fst (observed k h))

#print axioms wrapped_singleton
#print axioms found
#print axioms different_operations
#print axioms empty_readings


/-- Removing the unit of another operation would change a result. -/
theorem only_own_unit :
    convertsHere k (anyOf k [zero,zero]) (anyOf k [zero]) ∧
    ¬ convertsHere k (anyOf k [one,zero]) (anyOf k [zero]) := by
  refine ⟨included k (derivedInstance_of_sorted (bound := []) (type := .base "Item") ?_),fun h =>
    Bool.false_ne_true (congrArg Prod.fst (observed k h).symm)⟩
  exact SortedDerivedInstance.unitElim (bound := []) (pre := []) (post := [zero])
    (disjunction k) (unit := "Zero") rfl
    (.cons ((disjunction k).unit_hasType (unit := "Zero") rfl _) (.nil _ _))

/-- The fair enumerator cannot issue the forbidden contraction at any budget. -/
theorem never_offered (b : Nat) :
    (anyOf k [zero,allOf k [zero,one]], anyOf k [zero,zero,one]) ∉
      CollectionSearch.instances (theory k) b :=
  fun hit => (different_operations k).2 (included k ((CollectionSearch.covers _).sound _ _ hit))

#print axioms only_own_unit
#print axioms never_offered

end Mettapedia.GSLT.Compilation.Correctness.CollectionOperations
