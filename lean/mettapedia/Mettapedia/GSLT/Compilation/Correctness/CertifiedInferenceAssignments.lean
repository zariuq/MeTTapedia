module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceQueries

/-!
# When an inference instance has a finite argument representation

A telescope instance stores an assignment as a total function into
optional terms. A receipt describes exactly the declared places, in
order. It must not hide a value for an unrelated name. Primitive claims
are an independent source of partiality.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments.Meaning
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.TypeTheory.TelescopeJudgment (Var)

theorem read_index {α : Type} [DecidableEq α] {xs : List α} {x : α}
    (i : Var xs x) : variableAt x xs i.idx = some i := by
  induction i with
  | here => simp [variableAt,Var.idx]
  | there _ ih => simp [variableAt,Var.idx,ih]

variable (f : Family) {q : f.Question} {i : Fin f.rules.length}

def Represents (q : f.Question) (i : Fin f.rules.length)
    (inst : Instance f.object f.headers (f.rules.get i) q.concl) (xs : Values) : Prop :=
  xs.map Prod.fst = (f.rules.get i).context.map Prod.fst ∧
  (∀ t ∈ xs, t.2.2.isWellScopedAt ((show Nat from q.vars) + t.2.1)) ∧
  inst.assign = assign xs ∧
  ∀ c ∈ conditionsList [] (f.rules.get i).premises, f.permitted inst.assign c

theorem activate_iff (xs : Values)
    (inst : Instance f.object f.headers (f.rules.get i) q.concl) :
    f.activate q i xs = some inst ↔ f.Represents q i inst xs := by
  constructor
  · intro h
    have same := f.activation h
    simp only [activate] at h
    split at h
    · contradiction
    rename_i ok
    simp [not_or] at ok
    refine ⟨ok.1,fun ⟨x,n,t⟩ => ok.2 x n t,same,?_⟩
    rw [same]
    repeat' first | split at h | contradiction
    exact List.all_eq_true.mp (by assumption)
  · rintro ⟨namesEq,scopes,same,claims⟩
    have test := List.all_eq_true.mpr scopes
    have checks := List.all_eq_true.mpr claims
    have pre := List.all_eq_true.mpr inst.premises
    have facts := List.all_eq_true.mpr inst.facts
    have goal := inst.concl
    rw [same] at goal checks pre facts
    simp only [activate,namesEq,test,ne_eq,not_true_eq_false,Bool.not_true,
      Bool.false_eq_true,or_self,↓reduceIte]
    repeat' first | split | contradiction
    exact congrArg some (eq_of_heq (Instance.heq rfl same.symm))

/-- Every stored instance determines the value table uniquely once
the names are distinct. -/
theorem represents_unique {inst : Instance f.object f.headers (f.rules.get i) q.concl}
    {xs ys : Values} (nx : ((f.rules.get i).context.map Prod.fst).Nodup)
    (hx : f.Represents q i inst xs) (hy : f.Represents q i inst ys) : xs = ys := by
  have same := hx.2.2.1.symm.trans hy.2.2.1
  have names := hx.1.trans hy.1.symm
  have nodup : (xs.map Prod.fst).Nodup := hx.1.symm ▸ nx
  clear hx hy
  induction xs generalizing ys with
  | nil => simpa using names.symm
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨x,v⟩ := x
      obtain ⟨y,w⟩ := y
      simp only [List.map_cons,List.cons.injEq] at names
      obtain ⟨rfl,rest⟩ := names
      have values := congrFun same x
      simp [assign] at values
      subst w
      simp only [List.map_cons,List.nodup_cons] at nodup
      refine congrArg (List.cons _) (ih ?_ rest nodup.2)
      funext name
      by_cases eq : name = x
      · subst name
        have missing (zs : Values) (notIn : x ∉ zs.map Prod.fst) : zs.lookup x = none := by
          refine List.lookup_eq_none_iff.mpr fun z hz => ?_
          exact bne_iff_ne.mpr fun same => notIn (List.mem_map.mpr ⟨z,hz,same.symm⟩)
        have left := missing xs nodup.1
        have right := missing ys (rest ▸ nodup.1)
        exact left.trans right.symm
      · simpa [assign,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] using congrFun same name

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
