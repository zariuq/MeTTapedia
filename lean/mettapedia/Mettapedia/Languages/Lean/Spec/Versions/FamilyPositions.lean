module

public import Mettapedia.Languages.Lean.Spec.Versions.FamilyTerms

/-!
# Permissions by position and by name

A family is read by position in a mutual declaration, but later terms
use its global name. Distinct public names ensure both addresses return
exactly the same permission, even if a neighbouring record made a
different choice. The representation of an auxiliary family instead
uses the permissions of an earlier container.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision

open Layout Features Block

variable {i : Nat} {ty : InductiveType} {f : Features}
  {t : Theory} {r : Request} {policy : AxiomPolicy}

namespace FamilyPositions

private theorem named {ts : List InductiveType} {fs : List Features}
    (unique : (ts.map InductiveType.name).Nodup) (entry : ts[i]? = some ty) (flag : fs[i]? = some f) :
    ((ts.zip fs).find? fun p => nameEqB p.1.name ty.name) = some (ty,f) := by
  induction i generalizing ts fs with
  | zero =>
    cases ts <;> cases fs <;> simp_all [nameEqB_iff]
  | succ i ih =>
    cases ts with
    | nil => simp at entry
    | cons h ts =>
      cases fs with
      | nil => simp at flag
      | cons a fs =>
        rw [List.getElem?_cons_succ] at entry flag
        rw [List.map_cons,List.nodup_cons] at unique
        have different : h.name ≠ ty.name :=
          fun eq => unique.1 (eq.symm ▸ List.mem_map_of_mem (List.mem_of_getElem? entry))
        rw [List.zip_cons_cons,List.find?_cons]
        have unequal : nameEqB h.name ty.name = false := by
          cases test : nameEqB h.name ty.name with
          | true => exact (different (nameEqB_iff.mp test)).elim
          | false => rfl
        simp [unequal,ih unique.2 entry flag]

theorem lookup (shape : Request.Matches .v438 r) (distinct : (r.records.map ConstInfo.name).Nodup)
    {flags : List Features} (source : r.explicit = some flags)
    (entry : r.d.types[i]? = some ty) (published : i < r.d.norig)
    (flag : flags[i]? = some f) : r.lookup ty.name = some f := by
  have unique := distinct.sublist ((HeaderStage.subset shape).map ConstInfo.name)
  have noRepeat : ((r.d.types.take r.d.norig).map InductiveType.name).Nodup := by
    simpa only [typeInfos,List.map_map,Function.comp_def,typeInfo,ConstInfo.name] using unique
  have within : (r.d.types.take r.d.norig)[i]? = some ty :=
    (List.getElem?_take_of_lt published).trans entry
  rw [Request.lookup,source,Option.getD_some,named noRepeat within flag]
  rfl

theorem installed (checked : Family policy t r) {flags : List Features}
    (source : r.explicit = some flags) (entry : r.d.types[i]? = some ty) (published : i < r.d.norig)
    (flag : flags[i]? = some f) :
    (addFamily t r).index ty.name = some f := by
  change r.extend t.index ty.name = _
  rw [Request.extend,lookup checked.shape checked.distinct source entry published flag]
  rfl

theorem allows (checked : Family policy t r) (ok : t.Valid) {flags : List Features}
    (source : r.explicit = some flags) (entry : r.d.types[i]? = some ty) (published : i < r.d.norig)
    (flag : flags[i]? = some f) (test : Features → Bool) :
    (addFamily t r).allow test ty.name = test f := by
  have same : (addFamily t r).revision = .v438 := ok.revision
  rw [Theory.allow,same,installed checked source entry published flag]
  rfl

theorem inherited (checked : Family policy t r) (entry : r.d.types[i]? = some ty)
    {container : Container} (origin : ty.container = some container) :
    ∃ a rest prior, r.explicit = some (a::rest) ∧ t.index container.name = some prior ∧
      (a::rest)[i]? = some (auxiliary a prior) := by
  obtain ⟨a,rest,source,inheritance⟩ := checked.inherited
  obtain ⟨b,more,explicit,valid,_⟩ := checked.shape.2
  obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj (explicit.symm.trans source))
  have inTypes := (List.getElem?_eq_some_iff.mp entry).1
  have inFlags : i < (b::more).length := by rw [← valid.length]; exact inTypes
  have pair : (ty,(b::more)[i]) ∈ r.d.types.zip (b::more) := by
    have read : (r.d.types.zip (b::more))[i]? = some (ty,(b::more)[i]) := by
      have bound : i < (r.d.types.zip (b::more)).length := by
        rw [List.length_zip]; omega
      rw [List.getElem?_eq_getElem bound,List.getElem_zip]
      have same := (List.getElem?_eq_some_iff.mp entry).2
      rw [same]
    exact List.mem_of_getElem? read
  obtain ⟨prior,read,eq⟩ := inheritance _ _ pair _ origin
  exact ⟨b,more,prior,explicit,read,(List.getElem?_eq_getElem inFlags).trans (congrArg some eq)⟩

theorem no_auxiliary_eta (checked : Family policy t r) (entry : r.d.types[i]? = some ty)
    {container : Container} (origin : ty.container = some container) {flags : List Features}
    (source : r.explicit = some flags) (flag : flags[i]? = some f) : f.eta = false := by
  obtain ⟨a,rest,prior,explicit,_,hit⟩ := inherited checked entry origin
  cases Option.some.inj (explicit.symm.trans source)
  cases Option.some.inj (hit.symm.trans flag)
  rfl

end FamilyPositions
end Mettapedia.Languages.Lean.Spec.Revision
