module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion
public import Mettapedia.GSLT.Compilation.Correctness.CollectionNotation

/-!
# Collection notation in judgment arguments

A written pattern can already supply a collection at a collection type.
Alternatively a bare literal may stand for the application of a declared
constructor. Visit the judgment arguments and both endpoints of every
computed premise in lexical order, using the same operation choices as
the movement declarations. A list of declaration positions records each
nontrivial reading. Type checking takes place on the resulting operands.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Notation

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Rule)
open CollectionViews (Choice Walk)

variable {M : Type → Type} [Monad M] (w : Walk M)

def call (q : Judgments.Call) : M Judgments.Call :=
  return ⟨q.head,← CollectionViews.terms w q.args⟩

mutual
def premise : Judgments.Premise → M Judgments.Premise
  | .call c => return .call (← call w c)
  | .fresh x a body => return .fresh x a (← premises body)
  | .assuming c body => return .assuming (← call w c) (← premises body)
  | .proving k a b x y =>
    return .proving k a b (← CollectionViews.term w x) (← CollectionViews.term w y)
termination_by structural p => p

def premises : List Judgments.Premise → M (List Judgments.Premise)
  | [] => pure []
  | x :: xs => return (← premise x) :: (← premises xs)
termination_by structural xs => xs
end

def arguments (r : Rule) : M (List Judgments.Premise × Judgments.Call) :=
  return (← r.premises.mapM (premise w),← call w r.conclusion)

variable (l : LanguageDef.Source)

abbrev ChoiceAt := Rule × List (Choice l)

def menus (r : Rule) :=
  ((arguments CollectionViews.record r).run []).2.reverse.map (CollectionViews.candidates l)

def select (r : Rule) (cs : List (Choice l)) : Option (ChoiceAt l) := do
  guard (cs.any Option.isSome)
  let ((ps,q),[]) ← ((arguments (CollectionViews.read l []) r).run cs).toOption | none
  return ({r with premises := ps,conclusion := q},cs)

/-- The unaltered spelling occurs once, even if the traversal would
also have selected no head at any of its positions. -/
def alternatives (r : Rule) : List (ChoiceAt l) :=
  (r,[]) :: (List.sections (menus l r)).filterMap (select l r)

theorem at_rule {r : Rule} {v : ChoiceAt l} (seen : v ∈ alternatives l r) :
    v = (r,[]) ∨ List.Forall₂ (fun c menu => c ∈ menu) v.2 (menus l r) ∧
      v.2.any Option.isSome ∧ select l r v.2 = some v := by
  rcases List.mem_cons.mp seen with h | m
  · exact .inl h
  obtain ⟨cs,ok,read⟩ := List.mem_filterMap.mp m
  right
  have details := read
  simp only [select,guard,bind,pure,Option.bind_eq_some_iff] at details
  split at details
  · rename_i h
    obtain ⟨_,_,a,_,written⟩ := details
    split at written
    · cases written
      exact ⟨List.mem_sections.mp ok,h,read⟩
    · contradiction
  · simp at details

theorem retained {r : Rule} {v : ChoiceAt l} (seen : v ∈ alternatives l r) :
    v.1.name = r.name ∧ v.1.arguments = r.arguments ∧ v.1.afterObjects = r.afterObjects := by
  rcases at_rule l seen with rfl | ⟨_,has,read⟩
  · exact ⟨rfl,rfl,rfl⟩
  simp only [select,guard,has,ite_true,bind,pure,Option.bind_some,Option.bind_eq_some_iff] at read
  obtain ⟨_,_,read⟩ := read
  split at read
  · rw [← congrArg Prod.fst (Option.some.inj read)]
    exact ⟨rfl,rfl,rfl⟩
  · contradiction

/- Only the display flags change. Keep the operation positions in the
common signature so the resulting proof can be replayed there. -/
variable (scope : Rule → List String)

def localGrammar (r : Rule) : LanguageDef.Source :=
  {l with terms := l.terms.map (CollectionViews.display (scope r))}

def recordPositions (r : Rule) (v : ChoiceAt (localGrammar l scope r)) : ChoiceAt l :=
  (v.1,v.2.map (Option.map (Fin.cast (by simp [localGrammar]))))

def options (r : Rule) : List (ChoiceAt l) :=
  (alternatives (localGrammar l scope r) r).map (recordPositions l scope r)

theorem keep {r : Rule} {v : ChoiceAt l} (seen : v ∈ options l scope r) :
    v.1.name = r.name ∧ v.1.arguments = r.arguments ∧ v.1.afterObjects = r.afterObjects := by
  obtain ⟨u,chosen,rfl⟩ := List.mem_map.mp seen
  exact retained (localGrammar l scope r) (v := u) chosen

theorem in_scope {r : Rule} {v : ChoiceAt l} (seen : v ∈ options l scope r)
    {i : Fin l.terms.length} (used : some i ∈ v.2) : (l.terms.get i).label ∈ scope r := by
  obtain ⟨u,chosen,rfl⟩ := List.mem_map.mp seen
  obtain ⟨c,occurs,image⟩ := List.mem_map.mp used
  cases c with
  | none => contradiction
  | some j =>
    obtain rfl := Option.some.inj image
    rcases at_rule _ chosen with rfl | ⟨paired,_,_⟩
    · simp at occurs
    obtain ⟨p,atPos⟩ := List.mem_iff_get.mp occurs
    obtain ⟨len,aligned⟩ := List.forall₂_iff_get.mp paired
    have idx := p.isLt.trans_eq len
    have mem := aligned _ p.isLt idx
    rw [atPos] at mem
    have offered := List.get_mem (menus (localGrammar l scope r) r) ⟨p.val,idx⟩
    obtain ⟨k,_,eq⟩ := List.mem_map.mp offered
    rw [← eq] at mem
    have h := (CollectionViews.candidates_iff k j).mp mem
    rcases j with ⟨index,bound⟩
    simp only [localGrammar,List.get_eq_getElem,List.getElem_map] at h
    exact (CollectionViews.display_iff.mp h).1

def layouts (rs : List Rule) := List.sections (rs.map (options l scope))

theorem written (rs : List Rule) : rs.map (fun r => (r,[])) ∈ layouts l scope rs := by
  rw [layouts,List.mem_sections]
  induction rs with
  | nil => exact .nil
  | cons r rs ih => exact .cons (List.mem_map.mpr ⟨(r,[]),List.mem_cons_self,rfl⟩) ih

theorem positions {rs : List Rule} {xs : List (ChoiceAt l)} (h : xs ∈ layouts l scope rs) :
    List.Forall₂ (fun r x => x ∈ options l scope r) rs xs := by
  rw [layouts,List.mem_sections] at h
  induction rs generalizing xs with
  | nil => cases h; exact .nil
  | cons r rs ih =>
    cases h with
    | cons h t => exact .cons h (ih t)

#print axioms at_rule
#print axioms retained
#print axioms in_scope
#print axioms written
#print axioms positions

end Mettapedia.GSLT.Compilation.Correctness.AuthoredMotion.Notation
