module

public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABTHeadMap
public import Mettapedia.GSLT.LanguageDef.SchemeInstances

/-!
# When a higher-order scheme has a fixed origin

The term can still have free de Bruijn indices. A metavariable is
a different matter. Under unrestricted assignments even a metavariable
applied to a non-pattern list of arguments can observe a change.
Two projections past the end of that list separate it. This gives
a decision procedure for invariance without requiring modedness.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GroundSchemes

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Scheme

variable {K N X : Type}

def lower : K ⊕ N → Option K
  | .inl k => some k
  | .inr _ => none

def recover (t : Term (K ⊕ N)) := traverseHeads? lower t

theorem origin (t : Term K) : recover (N := N) (mapHeads Sum.inl t) = some t :=
  traverse_mapHeads _ _ (by intro; rfl) _

mutual
theorem recover_exact (p : Term (K ⊕ N)) (t : Term K)
    (read : recover p = some t) : p = mapHeads Sum.inl t := by
  cases p with
  | idx i => change some (Term.idx i) = some t at read; cases read; rfl
  | node h fs =>
    cases h with
    | inr n => contradiction
    | inl k =>
      simp only [recover,traverseHeads?,lower] at read
      change ((traverseFieldHeads? lower fs).bind (fun gs => some (.node k gs))) = some t at read
      obtain ⟨gs,ok,eq⟩ := Option.bind_eq_some_iff.mp read
      cases eq
      rw [recover_fields fs gs ok,mapHeads]

theorem recover_fields (fs : Fields (K ⊕ N)) (gs : Fields K)
    (read : traverseFieldHeads? lower fs = some gs) : fs = mapFieldHeads Sum.inl gs := by
  cases fs with
  | nil => cases read; rfl
  | cons n t ts =>
    rw [traverseFieldHeads?] at read
    obtain ⟨u,first,more⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨us,rest,eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    rw [recover_exact t u first,recover_fields ts us rest,mapFieldHeads]
end

mutual
theorem supply (f : K → X) (v : N → Term X) (d : Nat) (t : Term K) :
    fill f v d (mapHeads Sum.inl t) = mapHeads f t := by
  cases t with
  | idx => rfl
  | node k fs => simp only [mapHeads,fill,supply_fields f v d fs]

theorem supply_fields (f : K → X) (v : N → Term X) (d : Nat) (fs : Fields K) :
    fillFields f v d (mapFieldHeads Sum.inl fs) = mapFieldHeads f fs := by
  cases fs with
  | nil => rfl
  | cons n t ts =>
    simp only [mapFieldHeads,fillFields,supply f v (d+n) t,supply_fields f v d ts]
end

theorem arity (v : N → Term K) (d : Nat) (fs : Fields (K ⊕ N)) :
    (children (fillFields id v d fs)).length = (children fs).length := by
  cases fs with
  | nil => rfl
  | cons _ _ rest => simp only [children,fillFields,List.length_cons,arity v d rest]

theorem escape (n : N) (fs : Fields (K ⊕ N)) (d k : Nat) :
    fill id (fun _ => .idx ((children fs).length + k)) d (.node (.inr n) fs) =
      .idx (k+d) := by
  rw [fill,Term.substituteMany_idx,supplied]
  rw [List.getElem?_eq_none (by rw [arity]; omega),Option.getD_none,arity]
  congr 1; omega

mutual
theorem constant (p : Term (K ⊕ N)) (d : Nat) (t : Term K)
    (invariant : ∀ v, fill id v d p = t) : p = mapHeads Sum.inl t := by
  let base : N → Term K := fun _ => .idx 0
  cases p with
  | idx i => rw [← invariant base]; rfl
  | node h fs =>
    cases h with
    | inl c =>
      have fixed (v : N → Term K) := (invariant v).trans (invariant base).symm
      simp only [fill,Term.node.injEq,true_and] at fixed
      rw [← invariant base,fill,mapHeads]
      exact congrArg (Term.node (.inl c)) (constant_fields fs d _ fixed)
    | inr n =>
      have impossible : (Term.idx (0 + d) : Term K) = .idx (1 + d) := by
        rw [← escape n fs d 0,← escape n fs d 1,invariant,invariant]
      simp at impossible

theorem constant_fields (fs : Fields (K ⊕ N)) (d : Nat) (gs : Fields K)
    (invariant : ∀ v, fillFields id v d fs = gs) : fs = mapFieldHeads Sum.inl gs := by
  let base : N → Term K := fun _ => .idx 0
  cases fs with
  | nil => rw [← invariant base]; rfl
  | cons k t ts =>
    have fixed (v : N → Term K) := (invariant v).trans (invariant base).symm
    simp only [fillFields,Fields.cons.injEq,true_and] at fixed
    rw [← invariant base,fillFields,mapFieldHeads]
    exact congrArg₂ (Fields.cons k) (constant t (d+k) _ (fun v => (fixed v).1))
      (constant_fields ts d _ (fun v => (fixed v).2))
end

mutual
theorem unchanged (t : Term K) : mapHeads id t = t := by
  cases t with
  | idx => rfl
  | node _ fs => rw [mapHeads,unchangedFields fs]; rfl

theorem unchangedFields (fs : Fields K) : mapFieldHeads id fs = fs := by
  cases fs with
  | nil => rfl
  | cons _ t rest => rw [mapFieldHeads,unchanged t,unchangedFields rest]
end

theorem recover_iff (p : Term (K ⊕ N)) (d : Nat) (t : Term K) :
    recover p = some t ↔ ∀ v, fill id v d p = t := by
  constructor
  · intro h v
    rw [recover_exact p t h,supply]
    exact unchanged t
  · intro all
    rw [constant p d t all,origin]

theorem move_unchanged {p : Term (K ⊕ N)} {t : Term K} (ok : recover p = some t)
    (update : N → Term (K ⊕ N)) (d : Nat) :
    fill Sum.inl update d p = p := by
  rw [recover_exact p t ok,supply]

theorem compare {I : Type} (number : Term K → I) (canonical : Function.Injective number)
    {p q : Term (K ⊕ N)} {t u : Term K} (a : recover p = some t) (b : recover q = some u) :
    number t = number u ↔ p = q := by
  refine ⟨fun h => ?_,fun h => ?_⟩
  · rw [recover_exact p t a,recover_exact q u b,canonical h]
  · subst p
    exact congrArg number (Option.some.inj (a.symm.trans b))

end Mettapedia.Machines.GroundSchemes
