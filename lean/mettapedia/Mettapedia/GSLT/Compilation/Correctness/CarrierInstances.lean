module

public import Mettapedia.GSLT.Compilation.Correctness.FiringCompactness
public import Mettapedia.GSLT.LanguageDef.CarrierWellSorted

/-!
# Finite presentations for the declared atomic carriers

The carrier typing judgment has one potentially infinite family of
axioms, one per admissible atom and sort. A finite set of uses can be
represented by ordinary nullary constructor declarations. The terms,
bound contexts, rewrite program and witness are unchanged. The result
concerns typing at a specified sort. The untagged Pattern representation
alone cannot distinguish an atom from a nullary operation of the same
spelling.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierInstances

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open WellSorted (FreeTypeContext)
open TypedFirings (Fires)

structure Entry (l : Syntax.LanguageDef.Source) where
  atom : String
  sort : String
  valid : CarrierWellSorted.BuiltinAtomHasType l atom (.base sort)

variable {l : Syntax.LanguageDef.Source} {F : FreeTypeContext} {Γ : List TypeExpr}

def Entry.rule (v : Entry l) : GrammarRule where
  label := v.atom
  category := v.sort
  params := []
  syntaxPattern := []

def stage (xs : List (Entry l)) : Syntax.LanguageDef.Source :=
  { l with terms := l.terms ++ xs.map Entry.rule }

theorem includes {xs ys : List (Entry l)} (h : xs ⊆ ys) :
    (stage xs).terms ⊆ (stage ys).terms := by
  intro r member
  rcases List.mem_append.mp member with old | new
  · exact List.mem_append_left _ old
  · obtain ⟨v,m,rfl⟩ := List.mem_map.mp new
    exact List.mem_append_right _ (List.mem_map.mpr ⟨v,h m,rfl⟩)

theorem left (xs ys : List (Entry l)) : (stage xs).terms ⊆ (stage (xs ++ ys)).terms :=
  includes (fun _ m => List.mem_append_left _ m)

theorem right (xs ys : List (Entry l)) : (stage ys).terms ⊆ (stage (xs ++ ys)).terms :=
  includes (fun _ m => List.mem_append_right _ m)

theorem directed (l : Syntax.LanguageDef.Source) (F : FreeTypeContext) :
    Directed (· ≤ ·) (fun xs : List (Entry l) => WellSorted.HasType (stage xs) F) :=
  fun xs ys => ⟨xs ++ ys, fun _ _ _ => WellSorted.HasType.of_terms_subset (left xs ys),
    fun _ _ _ => WellSorted.HasType.of_terms_subset (right xs ys)⟩

private theorem atomic {atom a} (h : CarrierWellSorted.BuiltinAtomHasType l atom a) :
    ∃ xs : List (Entry l), WellSorted.HasType (stage xs) F Γ (.apply atom []) a := by
  obtain ⟨d,m,rfl,yes⟩ := h
  let v : Entry l := ⟨atom,d.name,⟨d,m,rfl,yes⟩⟩
  refine ⟨[v],.constructor (rule := v.rule) (List.mem_append_right _ ?_) ?_ .nil⟩
  · simp
  · simp [WellSorted.UsesBareCollection,GrammarRule.bareParams,Entry.rule]

mutual
theorem finite {Γ : List TypeExpr} {p a} (typed : CarrierWellSorted.HasType l F Γ p a) :
    ∃ xs : List (Entry l), WellSorted.HasType (stage xs) F Γ p a := by
  cases typed with
  | bvar hit => exact ⟨[],.bvar hit⟩
  | fvar hit => exact ⟨[],.fvar hit⟩
  | builtinAtom ok => exact atomic ok
  | constructor member notBare args =>
    obtain ⟨xs,h⟩ := finiteArgs args
    exact ⟨xs,.constructor (List.mem_append_left _ member) notBare h⟩
  | lambda body =>
    obtain ⟨xs,h⟩ := finite body
    exact ⟨xs,.lambda h⟩
  | multiLambda body =>
    obtain ⟨xs,h⟩ := finite body
    exact ⟨xs,.multiLambda h⟩
  | subst body value =>
    obtain ⟨xs,h⟩ := finite body
    obtain ⟨ys,g⟩ := finite value
    exact ⟨xs ++ ys,.subst (h.of_terms_subset (left xs ys)) (g.of_terms_subset (right xs ys))⟩
  | collection es =>
    obtain ⟨xs,h⟩ := finiteElements es
    exact ⟨xs,.collection h⟩
  | collectionConstructor member shape es =>
    obtain ⟨xs,h⟩ := finiteElements es
    exact ⟨xs,.collectionConstructor (List.mem_append_left _ member) shape h⟩
termination_by sizeOf p

theorem finiteArgs {Γ : List TypeExpr} {ps ts} (typed : CarrierWellSorted.ArgumentsHaveTypes l F Γ ps ts) :
    ∃ xs : List (Entry l), WellSorted.ArgumentsHaveTypes (stage xs) F Γ ps ts := by
  cases typed with
  | nil => exact ⟨[],.nil⟩
  | cons repr param head tail =>
    obtain ⟨xs,h⟩ := finite head
    obtain ⟨ys,g⟩ := finiteArgs tail
    exact ⟨xs ++ ys,.cons repr param (h.of_terms_subset (left xs ys)) (g.of_terms_subset (right xs ys))⟩
termination_by sizeOf ps

theorem finiteElements {Γ : List TypeExpr} {ps a} (typed : CarrierWellSorted.ElementsHaveTypes l F Γ ps a) :
    ∃ xs : List (Entry l), WellSorted.ElementsHaveType (stage xs) F Γ ps a := by
  cases typed with
  | nil => exact ⟨[],.nil _ _⟩
  | cons head tail =>
    obtain ⟨xs,h⟩ := finite head
    obtain ⟨ys,g⟩ := finiteElements tail
    exact ⟨xs ++ ys,.cons (h.of_terms_subset (left xs ys)) (g.of_terms_subset (right xs ys))⟩
termination_by sizeOf ps
end

variable {xs : List (Entry l)}

mutual
theorem reflect {Γ : List TypeExpr} {p a} (typed : WellSorted.HasType (stage xs) F Γ p a) :
    CarrierWellSorted.HasType l F Γ p a := by
  cases typed with
  | bvar hit => exact .bvar hit
  | fvar hit => exact .fvar hit
  | constructor member notBare args =>
    rcases List.mem_append.mp member with orig | added
    · exact .constructor orig notBare (reflectArgs args)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
      change WellSorted.ArgumentsHaveTypes _ _ _ _ [] at args
      cases args
      exact .builtinAtom v.valid
  | lambda body => exact .lambda (reflect body)
  | multiLambda body => exact .multiLambda (reflect body)
  | subst body value => exact .subst (reflect body) (reflect value)
  | collection es => exact .collection (reflectElements es)
  | collectionConstructor member shape es =>
    rcases List.mem_append.mp member with orig | added
    · exact .collectionConstructor orig shape (reflectElements es)
    · obtain ⟨v,_,rfl⟩ := List.mem_map.mp added
      simp [Entry.rule,GrammarRule.bareParams] at shape
termination_by sizeOf p

theorem reflectArgs {Γ : List TypeExpr} {ps ts} (typed : WellSorted.ArgumentsHaveTypes (stage xs) F Γ ps ts) :
    CarrierWellSorted.ArgumentsHaveTypes l F Γ ps ts := by
  cases typed with
  | nil => exact .nil
  | cons repr param head tail => exact .cons repr param (reflect head) (reflectArgs tail)
termination_by sizeOf ps

theorem reflectElements {Γ : List TypeExpr} {ps a} (typed : WellSorted.ElementsHaveType (stage xs) F Γ ps a) :
    CarrierWellSorted.ElementsHaveTypes l F Γ ps a := by
  cases typed with
  | nil => exact .nil
  | cons head tail => exact .cons (reflect head) (reflectElements tail)
termination_by sizeOf ps
end

theorem formation {p a} :
    CarrierWellSorted.HasType l F Γ p a ↔
      ∃ xs : List (Entry l), WellSorted.HasType (stage xs) F Γ p a :=
  ⟨finite,fun ⟨_,h⟩ => reflect h⟩

/-- All the visited sites, including repeated calls, share the same
finite set of atomic declarations. -/
theorem firing {n : Nat} {P : TypedFirings.Program n} {a b s w t ids} :
    Fires P (CarrierWellSorted.HasType l F) Γ a b s w t ids ↔
      ∃ xs : List (Entry l), Fires P (TypedFirings.typing (stage xs) F) Γ a b s w t ids :=
  TypedFirings.Compactness.fires_iff (directed l F) (fun _ _ _ => formation)

/-- Extra atomic declarations add no rewrite positions. Keep the
chosen resolution of names and collections at each occurrence. -/
def extendSites (sites : TypedOccurrences.Sites l) (xs : List (Entry l)) :
    TypedOccurrences.Sites (stage xs) :=
  ⟨sites.Site,sites.index,sites.formation,sites.rule⟩

/-- Exact source-to-program correspondence with the finite presentation
chosen after seeing the whole derivation. No assumption of a finite
carrier, closed goal or deterministic choice of a formation is required. -/
theorem compiled {env : Engine.RelationEnv} {sites : TypedOccurrences.Sites l}
    {a b s w t} {ids : List sites.Site} :
    (∃ tr : TypedOccurrences.WithTyping.Trace env l sites (CarrierWellSorted.HasType l F) Γ a b s w t,
      TypedFirings.visits tr = ids) ↔
    ∃ ys : List (Entry l), Fires (TypedFirings.compile env (extendSites sites ys))
      (TypedFirings.typing (stage ys) F) Γ a b s w t ids := by
  rw [← TypedFirings.exact_trace]
  exact firing

/-- An empty finite presentation is enough exactly in the ordinary
fragment. Even a closed term can require a strictly larger stage. -/
theorem empty_iff {p a} :
    WellSorted.HasType (stage ([] : List (Entry l))) F Γ p a ↔ WellSorted.HasType l F Γ p a := by
  simp [stage]

theorem literal_required (word : String) :
    let l := Syntax.LanguageDef.Source.ofRows "Words" [⟨"Text",.builtinString⟩] [] [] []
    let t := Pattern.apply word []
    let a := TypeExpr.base "Text"
    CarrierWellSorted.HasType l .empty [] t a ∧
      ¬ WellSorted.HasType l .empty [] t a ∧
      ∃ ys : List (Entry l), WellSorted.HasType (stage ys) .empty [] t a := by
  intro lang t a
  have yes : CarrierWellSorted.HasType lang .empty [] t a :=
    .builtinAtom ⟨⟨"Text",.builtinString⟩,List.mem_cons_self,rfl,rfl⟩
  refine ⟨yes,?_,formation.mp yes⟩
  intro h
  have yes' := WellSorted.checkHasType_complete_of_object h (by rfl)
  simp [WellSorted.checkHasType,lang,t,Syntax.LanguageDef.Source.ofRows] at yes'

theorem bad_integer (word : String) (invalid : word.toInt? = none) :
    ¬ CarrierWellSorted.HasType
      (Syntax.LanguageDef.Source.ofRows "Whole" [⟨"N",.builtinInt⟩] [] [] []) .empty []
      (.apply word []) (.base "N") := by
  intro h
  have checked := CarrierWellSorted.checkHasType_complete_of_object h (by rfl)
  simp [CarrierWellSorted.checkHasType,CarrierWellSorted.checkBuiltinAtomHasType,
    Syntax.LanguageDef.Source.ofRows,CarrierWellSorted.carrierAcceptsAtom,invalid] at checked

#print axioms compiled
#print axioms literal_required
#print axioms bad_integer

#print axioms formation
#print axioms firing

end Mettapedia.GSLT.Compilation.Correctness.CarrierInstances
