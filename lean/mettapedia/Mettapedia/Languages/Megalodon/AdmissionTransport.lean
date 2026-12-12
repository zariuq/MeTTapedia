module

public import Mettapedia.Languages.Megalodon.NativeAdmission

@[expose] public section

/-!
# Changing the import authority of an accepted Megalodon document

Parameters and imported facts require a grant for the exact typed object. Definitions,
proved theorems and conjectures have their own formation or proof checks. For a fixed
initial environment and fuel, the same accepted document produces the same final
environment under another authority exactly when its actual import requests are
granted. The two authorities may have different profile tags. This does not identify
the primitive tables of different starting environments.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.NativeAdmission

open MathdataKernel

def Granted (a : Authority) : Item → Prop
  | .parameter n tp => (n,tp) ∈ a.parameters
  | .known n p => ⟨n,p⟩ ∈ a.known
  | .definition .. | .theorem_ .. | .conjecture .. => True

theorem Admits.granted {a : Authority} {fuel : Nat} {s t : Environment} {i : Item}
    (h : Admits a fuel s i t) : Granted a i := by
  cases h with
  | parameter _ _ grant | known _ _ grant => exact grant
  | definition | theorem_ | conjecture => trivial

theorem Admits.changeAuthority {a b : Authority} {fuel : Nat} {s t : Environment} {i : Item}
    (h : Admits a fuel s i t) (granted : Granted b i) : Admits b fuel s i t := by
  cases h with
  | parameter fresh wf _ => exact .parameter fresh wf granted
  | known fresh wf _ => exact .known fresh wf granted
  | definition fresh wf norm typed => exact .definition fresh wf norm typed
  | theorem_ fresh wf proof => exact .theorem_ fresh wf proof
  | conjecture wf => exact .conjecture wf

private theorem AdmitsAll.grants {a : Authority} {fuel : Nat} {s t : Environment} {items : List Item}
    (h : AdmitsAll a fuel s items t) : ∀ i ∈ items, Granted a i := by
  induction h with
  | nil => simp
  | cons first _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl | later
    · exact first.granted
    · exact ih i later

private theorem AdmitsAll.changeAuthority {a b : Authority} {fuel : Nat} {s t : Environment}
    {items : List Item} (h : AdmitsAll a fuel s items t) (grants : ∀ i ∈ items, Granted b i) :
    AdmitsAll b fuel s items t := by
  induction h with
  | nil => exact .nil _
  | cons first _ ih =>
    exact .cons (first.changeAuthority (grants _ (List.mem_cons_self ..)))
      (ih (fun i hi => grants i (List.mem_cons_of_mem _ hi)))

theorem recheck_iff_granted {a : Authority} (b : Authority) {fuel : Nat} {s t : Environment}
    {items : List Item} (ok : checkAll a fuel s items = some t) :
    checkAll b fuel s items = some t ↔ ∀ i ∈ items, Granted b i := by
  rw [checkAll_iff]
  exact ⟨AdmitsAll.grants, ((checkAll_iff _ _ _ _ _).mp ok).changeAuthority⟩

/-- A missing grant causes refusal of the entire batch, rather than a different
successful environment. -/
theorem recheck_refused_iff {a : Authority} (b : Authority) {fuel : Nat} {s t : Environment}
    {items : List Item} (ok : checkAll a fuel s items = some t) :
    checkAll b fuel s items = none ↔ ∃ i ∈ items, ¬ Granted b i := by
  classical
  constructor
  · intro refused
    by_contra! h
    have accepted := (recheck_iff_granted b ok).mpr h
    simp [refused] at accepted
  · rintro ⟨i, member, missing⟩
    cases checked : checkAll b fuel s items with
    | none => rfl
    | some after => exact (missing (((checkAll_iff _ _ _ _ _).mp checked).grants i member)).elim

end Mettapedia.Languages.Megalodon.NativeAdmission

end
