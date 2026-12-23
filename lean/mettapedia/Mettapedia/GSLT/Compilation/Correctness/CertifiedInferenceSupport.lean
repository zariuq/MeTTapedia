module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceEnumeration

/-!
# The semantic boundary of finite receipts

The places in a rule tell exactly which names an assignment must
supply. The representation theorem reconstructs the whole function,
including its value at every name outside the declaration. No finite
enumeration of assignments is assumed. Primitive conditions and
dangling de Bruijn indices remain separate requirements.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family

open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning
open Mettapedia.OSLF.MeTTaIL.Syntax

def Complete (names : List String) (a : Assign Pattern) : Prop :=
  ∀ x, (a x).isSome ↔ x ∈ names

def Scoped (depth : Nat) (a : Assign Pattern) : Prop :=
  ∀ x n t, a x = some (n,t) → t.isWellScopedAt (depth+n)

def encode (names : List String) (a : Assign Pattern) : Values :=
  names.map fun x => (x,(a x).getD (0,.bvar 0))

theorem domain (xs : Values) : Complete (xs.map Prod.fst) (assign xs) := by
  intro x
  simp [assign]

theorem at_name (names : List String) (a : Assign Pattern) (x : String) :
    assign (encode names a) x = if x ∈ names then some ((a x).getD (0,.bvar 0)) else none := by
  induction names with
  | nil => simp [assign,encode]
  | cons y ys ih =>
    by_cases same : x = y
    · subst y
      simp [assign,encode]
    · simpa [assign,encode,List.lookup_cons,same,beq_eq_false_iff_ne.mpr same] using ih

theorem decode {names : List String} {a : Assign Pattern} (ok : Complete names a) :
    assign (encode names a) = a := by
  funext x
  simp only [at_name,← ok x]
  cases a x <;> rfl

theorem scoped_of_values {depth : Nat} {xs : Values}
    (h : ∀ t ∈ xs, t.2.2.isWellScopedAt (depth + t.2.1)) : Scoped depth (assign xs) := by
  intro x n t seen
  obtain ⟨pre,post,rfl,_⟩ := List.lookup_eq_some_iff.mp seen
  exact h (x,n,t) (List.mem_append.mpr (.inr List.mem_cons_self))

theorem encoded_scopes {names : List String} {depth : Nat} {a : Assign Pattern}
    (ok : Complete names a) (scope : Scoped depth a) :
    ∀ t ∈ encode names a, t.2.2.isWellScopedAt (depth + t.2.1) := by
  intro t h
  obtain ⟨x,member,rfl⟩ := List.mem_map.mp h
  obtain ⟨⟨n,y⟩,seen⟩ := Option.isSome_iff_exists.mp ((ok x).mpr member)
  simpa only [seen,Option.getD_some] using scope x n y seen

variable (f : Family) {q : f.Question} {i : Fin f.rules.length}

theorem supported_iff (d : Instance f.object f.headers (f.rules.get i) q.concl) :
    f.Supported (q := q) (.inr ⟨i,d⟩) ↔
      Complete ((f.rules.get i).context.map Prod.fst) d.assign ∧
      Scoped q.vars d.assign ∧
      ∀ c ∈ conditionsList [] (f.rules.get i).premises, f.permitted d.assign c := by
  constructor
  · rintro ⟨xs,names,scope,eq,guard⟩
    refine ⟨?_,?_,guard⟩
    · rw [← names,eq]
      exact domain xs
    · rw [eq]
      exact scoped_of_values scope
  · rintro ⟨ok,scope,guard⟩
    refine ⟨_,?_,encoded_scopes ok scope,(decode ok).symm,guard⟩
    simp [encode,List.map_map,Function.comp_def]

/-- Every recoverable instance has a canonical value table. In
particular, additional action on unrelated names is observable if the
entire dependent derivation is to be preserved. -/
theorem canonical {d : Instance f.object f.headers (f.rules.get i) q.concl}
    {xs : Values} (unique : ((f.rules.get i).context.map Prod.fst).Nodup)
    (h : f.Represents q i d xs) :
    xs = encode ((f.rules.get i).context.map Prod.fst) d.assign := by
  obtain ⟨ok,scope,guard⟩ := (f.supported_iff (q := q) d).mp ⟨xs,h⟩
  apply f.represents_unique unique h
  exact ⟨by simp [encode,List.map_map,Function.comp_def],encoded_scopes ok scope,
    (decode ok).symm,guard⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Family
