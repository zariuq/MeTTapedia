module

public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementReading
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSchemes

/-!
# Applied sorts in conditions of a declaration

An ordinary sort has its usual spelling. A family application has a
type term in the parameter telescope. Its fresh local name can occur in
a field that expects an ordinary spelling. The name is looked up only
in the type context of this declaration. The term is interpreted in the
original telescope, with all its arguments, without introducing any
extra variable or globally visible sort.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LocalSortReferences

open Mettapedia.GSLT.LanguageDef
open Mettapedia.OSLF.MeTTaIL.Syntax (TypeExpr)
open ModuleSource
open ParametricDecode (Hypothesis)
open JudgmentTelescopes (LocalSorts)
open LbnfDecode (Decode)
open DependentJudgments

abbrev Domain := InductiveSyntax.Term
abbrev Annotation := TypeExpr ⊕ Domain

def annotation {V : Type} (name : V → String) (s : Parametric.SortExpr V) : Annotation :=
  match IndexedSchemes.annotation name s with
  | .ok t => .inl t
  | .error _ => .inr (IndexedSchemes.sortTerm name s)

def table (occupied : List String) : List Domain → LocalSorts
  | [] => []
  | t :: ts =>
    let x := FormationLaws.fresh occupied "sort"
    (x,t) :: table (x :: occupied) ts

variable {occupied : List String} {xs : List Domain} {x : String} {t : Domain}

theorem fresh (used : x ∈ occupied) : x ∉ (table occupied xs).map Prod.fst := by
  induction xs generalizing occupied with
  | nil => simp [table]
  | cons a rest ih =>
    rw [table,List.map_cons,List.mem_cons]
    rintro (eq | after)
    · change x = FormationLaws.fresh occupied "sort" at eq
      exact (FormationLaws.fresh_spec occupied "sort").2 (eq ▸ used)
    · exact ih (List.mem_cons_of_mem _ used) after

theorem distinct (occupied : List String) (xs : List Domain) :
    ((table occupied xs).map Prod.fst).Nodup := by
  induction xs generalizing occupied with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
    rw [table,List.map_cons,List.nodup_cons]
    exact ⟨fresh List.mem_cons_self,ih _⟩

theorem assigned (listed : (x,t) ∈ table occupied xs) : (table occupied xs).lookup x = some t := by
  induction xs generalizing occupied with
  | nil => contradiction
  | cons a rest ih =>
    rw [table,List.mem_cons] at listed
    rw [table,List.lookup_cons]
    rcases listed with eq | later
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp
    · have diff : x ≠ FormationLaws.fresh occupied "sort" := by
        intro same
        have here := List.mem_map_of_mem (f := Prod.fst) later
        exact fresh (by simp [same]) here
      simp [beq_eq_false_iff_ne.mpr diff,ih later]

def refer (entries : LocalSorts) : Annotation → Decode TypeExpr
  | .inl ordinary => return ordinary
  | .inr dependent => do
    let some (name,_) := entries.find? (·.2 == dependent) | throw "absent local sort"
    return .base name

theorem covers (occupied : List String) (xs : List Domain) :
    (table occupied xs).map Prod.snd = xs := by
  induction xs generalizing occupied <;> simp [table, *]

theorem reference (listed : t ∈ xs) :
    ∃ x, refer (table occupied xs) (.inr t) = .ok (.base x) ∧
      (table occupied xs).lookup x = some t := by
  unfold refer
  cases h : (table occupied xs).find? (·.2 == t) with
  | none =>
    rw [← covers occupied xs] at listed
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp listed
    exact False.elim (List.find?_eq_none.mp h p hp (by simp))
  | some p =>
    obtain ⟨name,a⟩ := p
    have eq : a = t := by simpa using List.find?_some h
    subst a
    exact ⟨name,by simp [h,pure,Except.pure],assigned (List.mem_of_find?_eq_some h)⟩

theorem original {n : Nat} (scope : Names n) (used : x ∈ occupied) :
    localTypes scope (table occupied xs) x = scope x := by
  have missing : (table occupied xs).lookup x = none := by
    refine List.lookup_eq_none_iff.mpr fun p hp => ?_
    have ne : x ≠ p.1 := by
      intro eq
      exact fresh used (eq.symm ▸ List.mem_map_of_mem (f := Prod.fst) hp)
    simp [ne]
  simp [localTypes,missing]

/-- Every applied field has exactly the interpretation of the supplied
type term in the parameter telescope. Names that were in use already
remain available with their original interpretation. -/
theorem read_reference {n : Nat} (scope : Names n) (listed : t ∈ xs) :
    ∃ x, refer (table occupied xs) (.inr t) = .ok (.base x) ∧
      localTypes scope (table occupied xs) x =
        DependentSignatures.read DependentFormation.Standard.defaults.projections scope t := by
  obtain ⟨x,seen,atName⟩ := reference (occupied := occupied) listed
  exact ⟨x,seen,by simp [localTypes,atName]⟩

def names : Domain → List String
  | .name x => [x]
  | .app f x | .arrow f x => names f ++ names x
  | .pi x a b => x :: (names a ++ names b)
  | .project owner _ t => owner :: names t

def annotations : Hypothesis Annotation → List Annotation
  | .call _ | .absent .. => []
  | .fresh _ a ps => a :: ps.flatMap annotations
  | .assuming _ ps => ps.flatMap annotations
  | .each _ _ p => annotations p
  | .proving _ bs ends _ _ => bs ++ ends.toList.flatMap (fun p => [p.1,p.2])

def prepare (bound : List String) (ps : List (Hypothesis Annotation)) :
    Decode (LocalSorts × List (Hypothesis TypeExpr)) := do
  let fields := ps.flatMap annotations
  let avoid := bound ++ fields.flatMap (Sum.elim TypeExpr.baseNames names)
  let entries := table avoid (fields.filterMap Sum.getRight?)
  return (entries, ← ps.mapM (ParametricDeclarations.hypothesis (refer entries)))

/-- In the scope actually used to read the clause, a reference selected
by the adapter denotes the entire applied sort in the parameter telescope.
This statement applies also to an annotation below a local hypothesis. -/
theorem prepared_sort {bound : List String} {ps : List (Hypothesis Annotation)}
    {entries : LocalSorts} {written : List (Hypothesis TypeExpr)}
    (ok : prepare bound ps = .ok (entries,written))
    (listed : Sum.inr t ∈ ps.flatMap annotations)
    (args : List ContextualOperationDeclarations.Argument) (goal : ParametricDecode.Goal)
    (env : Environment) :
    ∃ x, x ∉ bound ∧ refer entries (.inr t) = .ok (.base x) ∧
      ((Motion.Clause.mk args written goal entries).scope env).sort (.base x) =
        DependentSignatures.read DependentFormation.Standard.defaults.projections env.sorts t := by
  let fields := ps.flatMap annotations
  let avoid := bound ++ fields.flatMap (Sum.elim TypeExpr.baseNames names)
  let values := fields.filterMap Sum.getRight?
  have hit : t ∈ values := List.mem_filterMap.mpr ⟨_,listed,rfl⟩
  have key : table avoid values = entries := by
    unfold prepare at ok
    obtain ⟨_,_,eq⟩ := SortReadback.bind_ok ok
    exact (Prod.mk.inj (Except.ok.inj eq)).1
  subst entries
  obtain ⟨x,seen,atName⟩ := reference (occupied := avoid) hit
  refine ⟨x,?_,seen,?_⟩
  · intro used
    obtain ⟨before,after,shape,_⟩ := List.lookup_eq_some_iff.mp atName
    apply fresh (xs := values) (List.mem_append_left (fields.flatMap
      (Sum.elim TypeExpr.baseNames names)) used)
    change x ∈ (table avoid values).map Prod.fst
    rw [shape]
    simp
  · change localTypes env.sorts (table avoid values) x = _
    simp [localTypes,atName]

#print axioms distinct
#print axioms original
#print axioms read_reference
#print axioms prepared_sort

end Mettapedia.GSLT.Compilation.Correctness.LocalSortReferences
