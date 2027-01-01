module

public import Mettapedia.OSLF.Framework.ObserverScopedExtension
public import Mathlib.Data.List.Perm.Basic

/-!
# Exact occurrence semantics of a cut instrument

On a closed bag spine, one complete match is produced per list position.
The result contains the chosen member and all remaining occurrences. Even
equal members can therefore give multiple identical raw matches. The
quotient by permutation forgets their order and keeps multiplicity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.ObserverExtension.Scoped

open Mettapedia.OSLF.MeTTaIL
open Syntax Match MatchSpec Engine ContextualStep ReflectiveCanonical ReflectiveSubstitution
open ObserverReconstruction

namespace Bag

variable {base : BasePremiseEvaluator} {lang : LanguageDef.Source} {sort : String}
  {xs ys : List Pattern} {item : Pattern}

def bindings (item : Pattern) (rest : List Pattern) : Bindings :=
  [("rest",.collection .hashBag rest none),("item",item)]

theorem unary (q t : Pattern) : matchArgs [q] [t] = matchPattern q t := by
  rw [matchArgs,matchArgs]
  generalize matchPattern q t = bs
  induction bs with
  | nil => rfl
  | cons h t ih =>
    rw [List.flatMap_cons, ih]
    rfl

theorem exact_matches (sort : String) (xs : List Pattern) :
    matchPattern (rule sort).left (request sort xs) =
      xs.zipIdx.map fun entry => bindings entry.1 (xs.eraseIdx entry.2) := by
  simp only [rule, request, matchPattern, beq_self_eq_true, List.length_cons,
    List.length_nil, Bool.and_self, ↓reduceIte, unary]
  change matchBag [.fvar "item"] (some "rest") .hashBag xs = _
  rw [matchBag]
  generalize xs.zipIdx = entries
  induction entries with
  | nil => rfl
  | cons entry entries ih =>
    rw [List.flatMap_cons, ih, List.map_cons]
    simp only [matchPattern,matchBag]
    rfl

theorem occurrence_count (sort : String) (xs : List Pattern) :
    (matchPattern (rule sort).left (request sort xs)).length = xs.length := by
  rw [exact_matches,List.length_map,List.length_zipIdx]

theorem delivers (sort : String) (item : Pattern) (rest : List Pattern) :
    applyRuleBindings (rule sort) (bindings item rest) = reply sort item rest := by
  change Pattern.apply (split sort)
    [Substitution.liftBVars 0 0 item, Substitution.liftBVars 0 0 (.collection .hashBag rest none)] = _
  rw [Substitution.liftBVars_zero,Substitution.liftBVars_zero]
  rfl

theorem match_at (sort : String) (xs : List Pattern) (i : ℕ) (h : i < xs.length) :
    bindings xs[i] (xs.eraseIdx i) ∈ matchPattern (rule sort).left (request sort xs) := by
  rw [exact_matches]
  exact List.mem_map.mpr ⟨(xs[i], i),
    List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h), rfl⟩

theorem generated {cut : CollType} {opened bags : List String} (admitted : sort ∈ bags)
    (xs : List Pattern) (i : ℕ) (h : i < xs.length) :
    Step base (extend lang cut opened bags) (request sort xs)
      (reply sort xs[i] (xs.eraseIdx i)) := by
  have step := step_of_premiseFree_match (base := base)
    (bag_rule (lang := lang) (cut := cut) (opened := opened) admitted) rfl
    (source := request sort xs) (bindings := bindings xs[i] (xs.eraseIdx i))
    (by rw [matchPatternForRule_eq_syntactic]; exact match_at _ _ _ _)
  rwa [applyBindingsForRule, applyBindingsForRuleUsing_empty, delivers] at step

theorem step_iff (clear : Isolated lang (select sort) (rule sort))
    (xs : List Pattern) (out : Pattern) :
    Step base lang (request sort xs) out ↔
      ∃ i, ∃ h : i < xs.length, out = reply sort xs[i] (xs.eraseIdx i) := by
  refine (isolated_iff (base := base) clear rfl [.collection .hashBag xs none] _).trans ?_
  constructor
  · rintro ⟨b,h,e⟩
    change b ∈ matchPattern (rule sort).left (request sort xs) at h
    rw [exact_matches] at h
    obtain ⟨⟨item,i⟩,hi,rfl⟩ := List.mem_map.mp h
    obtain ⟨lt,read⟩ := List.getElem?_eq_some_iff.mp
      (List.mk_mem_zipIdx_iff_getElem?.mp hi)
    subst item
    exact ⟨i,lt,e.symm.trans (delivers _ _ _)⟩
  · rintro ⟨i,h,rfl⟩
    exact ⟨_, match_at _ _ _ h, delivers _ _ _⟩

def Peels (base : BasePremiseEvaluator) (lang : LanguageDef.Source) (sort : String)
    (xs : List Pattern) (item : Pattern) (rest : List Pattern) :=
  Step base lang (request sort xs) (reply sort item rest)

theorem peel_iff (clear : Isolated lang (select sort) (rule sort)) :
    Peels base lang sort xs item ys ↔
      ∃ i, ∃ h : i < xs.length, item = xs[i] ∧ ys = xs.eraseIdx i := by
  rw [Peels,step_iff clear]
  simp [reply]

theorem peel_perm (clear : Isolated lang (select sort) (rule sort))
    (h : Peels base lang sort xs item ys) : (item :: ys).Perm xs := by
  obtain ⟨i,hi,rfl,rfl⟩ := (peel_iff clear).mp h
  exact List.getElem_cons_eraseIdx_perm hi

theorem peel_member (base : BasePremiseEvaluator)
    (clear : Isolated lang (select sort) (rule sort)) (h : item ∈ xs) :
    ∃ ys, Peels base lang sort xs item ys := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨_,(peel_iff clear).mpr ⟨i,hi,e.symm,rfl⟩⟩

theorem cut_iff (base : BasePremiseEvaluator)
    (clear : Isolated lang (select sort) (rule sort)) :
    (∃ rest, Peels base lang sort xs item rest ∧ rest.Perm ys) ↔
      xs.Perm (item :: ys) := by
  constructor
  · rintro ⟨rest,h,p⟩
    exact (peel_perm clear h).symm.trans (p.cons _)
  · intro p
    have mem : item ∈ xs := p.symm.subset (List.mem_cons_self ..)
    obtain ⟨rest,h⟩ := peel_member base clear mem
    exact ⟨rest,h, ((peel_perm clear h).trans p).cons_inv⟩

end Bag

end Mettapedia.OSLF.Framework.ObserverExtension.Scoped

