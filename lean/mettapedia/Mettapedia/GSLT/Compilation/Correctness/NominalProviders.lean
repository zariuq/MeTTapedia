module

public import Mettapedia.GSLT.Compilation.Correctness.RelationReads
public import Mettapedia.GSLT.Compilation.Correctness.StepNames

/-!
# Finite support of a relation service

For a query and one proposed answer we need the action on only
finitely many names. Thus closure under exchanges outside the
declared support gives equivariance under every permutation fixing
that support, including permutations with infinite support.
A finite family of issued answers contributes only the free names
of its requests and returns.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FreeNames

open Mettapedia.OSLF.MeTTaIL Syntax
open LanguageDef.Pattern (renameFVars renameFVars_comp renameFVars_id)
open Substitution (freeVars)
open Engine (RelationEnv)
open RelationReads

variable {env : RelationEnv} {literals : List String} {σ τ : Equiv.Perm String}

theorem Offers.then_perm (first : Offers σ env) (second : Offers τ env) :
    Offers (σ.trans τ) env := by
  intro n xs ys seen
  have mapped := second _ _ _ (first n xs ys seen)
  simp only [List.map_map,Function.comp_def,renameFVars_comp] at mapped
  exact mapped

private theorem outside (h : Fixes σ literals) {a : String} (out : a ∉ literals) : σ a ∉ literals :=
  fun hit => out (σ.injective (h _ hit) ▸ hit)

private theorem imitate (service : ProviderSupport env literals) (fixed : Fixes σ literals)
    (names : List String) : ∃ ρ : Equiv.Perm String, Offers ρ env ∧ Fixes ρ literals ∧
        ∀ x ∈ names, ρ x = σ x := by
  induction names with
  | nil =>
    refine ⟨Equiv.refl _,?_,fun _ _ => rfl,by simp⟩
    intro n xs ys seen
    change ys.map (renameFVars id) ∈ env.tuples n (xs.map (renameFVars id))
    simpa only [show renameFVars id = id from funext renameFVars_id,List.map_id] using seen
  | cons a rest ih =>
    obtain ⟨ρ,good,kept,agree⟩ := ih
    by_cases h : a ∈ literals
    · exact ⟨ρ,good,kept,List.forall_mem_cons.mpr ⟨(kept a h).trans (fixed a h).symm,agree⟩⟩
    have left := outside kept h
    have right := outside fixed h
    let flip := Equiv.swap (ρ a) (σ a)
    refine ⟨ρ.trans flip,good.then_perm (service _ _ left right),?_,?_⟩
    · intro x m
      change flip (ρ x) = x
      rw [kept x m]
      exact swap_avoids left right x m
    · rw [List.forall_mem_cons]
      refine ⟨Equiv.swap_apply_left _ _,?_⟩
      intro x m
      by_cases e : x = a
      · subst x
        exact Equiv.swap_apply_left _ _
      · change flip (ρ x) = σ x
        rw [agree x m]
        exact Equiv.swap_apply_of_ne_of_ne (by rw [← agree x m]; exact ρ.injective.ne e)
          (σ.injective.ne e)

private theorem identical {xs : List Pattern}
    (agree : ∀ x ∈ xs.flatMap freeVars, σ x = τ x) :
    xs.map (renameFVars σ) = xs.map (renameFVars τ) := by
  have fix : Fixes (σ.trans τ.symm) (xs.flatMap freeVars) := by
    intro x m
    exact (congrArg τ.symm (agree x m)).trans (τ.symm_apply_apply _)
  have read := congrArg (List.map (renameFVars τ)) fix.still
  have cancel : (fun x => τ ((σ.trans τ.symm) x)) = ⇑σ := by ext x; simp
  simpa only [List.map_map,Function.comp_def,renameFVars_comp,cancel] using read

theorem ProviderSupport.offers (service : ProviderSupport env literals) (fixed : Fixes σ literals) :
    Offers σ env := by
  intro n xs ys seen
  obtain ⟨ρ,good,_,same⟩ := imitate service fixed (xs.flatMap freeVars ++ ys.flatMap freeVars)
  obtain ⟨a,b⟩ := List.forall_mem_append.mp same
  rw [← identical a,← identical b]
  exact good _ _ _ seen

theorem ProviderSupport.iff_membership (service : ProviderSupport env literals)
    (fixed : Fixes σ literals) (name : String) (xs ys : List Pattern) :
    ys.map (renameFVars σ) ∈ env.tuples name (xs.map (renameFVars σ)) ↔ ys ∈ env.tuples name xs := by
  refine ⟨?_, service.offers fixed name xs ys⟩
  intro seen
  have back : Fixes σ.symm literals := fun x m =>
    (congrArg σ.symm (fixed x m).symm).trans (σ.symm_apply_apply x)
  have cancel : (fun x => σ.symm (σ x)) = id := by ext x; simp
  simpa only [List.map_map,Function.comp_def,renameFVars_comp,cancel,
    show renameFVars id = id from funext renameFVars_id,List.map_id] using service.offers back _ _ _ seen

theorem provider_iff :
    ProviderSupport env literals ↔ ∀ π : Equiv.Perm String, Fixes π literals → Offers π env :=
  ⟨fun h _ p => h.offers p,fun h _ _ a b => h _ (swap_avoids a b)⟩

def namesOf (u : Use) := u.request.flatMap freeVars ++ u.result.flatMap freeVars

theorem ProviderSupport.extended (service : ProviderSupport env literals) (extra : List Use) :
    ProviderSupport (extend env extra) (literals ++ extra.flatMap namesOf) := by
  rw [provider_iff]
  intro π fixed n xs ys seen
  obtain ⟨old,new⟩ := fixed.append
  simp only [extend,List.mem_append] at seen ⊢
  rcases seen with known | supplied
  · exact .inl (service.offers old n xs ys known)
  · right
    obtain ⟨u,accept,entry⟩ := List.mem_filterMap.mp supplied
    split at entry
    · rename_i h
      obtain ⟨rfl,rfl⟩ := h
      cases Option.some.inj entry
      have both := (new.part accept).append
      rw [both.1.still,both.2.still]
      apply List.mem_filterMap.mpr
      exact ⟨u,accept,by simp⟩
    · contradiction

end Mettapedia.GSLT.Compilation.Correctness.FreeNames
