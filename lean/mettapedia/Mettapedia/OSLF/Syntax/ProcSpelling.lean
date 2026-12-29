module

public import Mettapedia.OSLF.Syntax.ProcInterpretationDomain

/-!
# Changing the spelling of a lexical declaration

Both active and quoted occurrences keep their binding positions.
A valuation can agree on the relevant indices without being defined
at every index. In particular failing to find a variable is preserved.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


variable {Γ Δ : Ctx psig} {a : Plan} {bound : List ℕ}

def Within (a : Plan) (xs : List ℕ) := ∀ x ∈ xs, x < a.base

theorem within_append {xs ys : List ℕ} : Within a (xs ++ ys) ↔ Within a xs ∧ Within a ys := by
  simp [Within,or_imp,forall_and]

theorem within_cons {x : ℕ} {xs : List ℕ} : Within a (x :: xs) ↔ x < a.base ∧ Within a xs := by
  simp [Within,or_imp,forall_and]

structure Follows (a : Plan) (bound : List ℕ) (u v : Valuation Γ) : Prop where
  data : ∀ x, x < a.base → u.data (a.resolve bound x) = v.data x
  channel : ∀ x, x < a.base → u.channel (a.resolve bound x) = v.channel x

variable {u v : Valuation Γ}

theorem Follows.push (r : Follows a bound u v) (x : ℕ) :
    Follows a (x :: bound) (u.push (a.binder x)) (v.push x) := by
  constructor <;> intro i small <;> by_cases eq : x = i
  all_goals try
    subst i
    simp [Valuation.push,Plan.resolve]
  all_goals
    have old : a.resolve (x :: bound) i = a.resolve bound i := by
      simp [Plan.resolve,Ne.symm eq]
    have apart : a.binder x ≠ a.resolve bound i := by
      unfold Plan.resolve
      split
      · exact fun h => eq (a.injective h)
      · unfold Plan.binder; split <;> omega
    simp only [Valuation.push,old,ite_eq_right apart,ite_eq_right eq]
  · rw [r.data i small]
  · rw [r.channel i small]

theorem Follows.name (r : Follows a bound u v) (n : Name) (h : Within a (nameVars n)) :
    u.name (renameName (a.resolve bound) n) = v.name n := by
  cases n with
  | var x => exact r.channel x (h x (by simp [nameVars]))
  | _ => rfl

mutual
theorem Follows.value (r : Follows a bound u v) : ∀ d : Data, Within a (dataVars d) →
    u.value (renameData (a.resolve bound) d) = v.value d
  | .atom _,_ => by rw [renameData,Valuation.value,Valuation.value]
  | .var x,h => by
    rw [renameData,Valuation.value,Valuation.value,r.data x (h x (by simp [dataVars]))]
  | .name n,h => by rw [dataVars] at h; rw [renameData,Valuation.value,Valuation.value,r.name n h]
  | .tuple ds,h => by rw [dataVars] at h; rw [renameData,Valuation.value,Valuation.value,r.values ds h]
termination_by structural d _ => d

theorem Follows.values (r : Follows a bound u v) : ∀ ds : List Data, Within a (ds.flatMap dataVars) →
    u.values (ds.map (renameData (a.resolve bound))) = v.values ds
  | [],_ => rfl
  | d :: ds,h => by
    rw [List.flatMap_cons,within_append] at h
    rw [List.map_cons,Valuation.values,Valuation.values,r.value d h.1,r.values ds h.2]
termination_by structural ds _ => ds
end

def inputIndices (cs : List JoinClause) := cs.flatMap fun c => nameVars c.channel

theorem Follows.channels (r : Follows a bound u v) (cs : List JoinClause)
    (h : Within a (inputIndices cs)) :
    u.channels (renameClauses a bound cs) = v.channels cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨single,tail⟩ := within_append.mp h
    rw [show renameClauses a bound (c :: cs) =
          ⟨renameName (a.resolve bound) c.channel,renamePat a.binder c.pattern⟩ ::
            renameClauses a bound cs from rfl, Valuation.channels,Valuation.channels]
    dsimp only
    rw [r.name c.channel single,ih tail]

/-- The contexts may be expressed using different lists of names.
The constructor witnesses that the intrinsic contexts coincide. -/
inductive Aligned (a : Plan) (bound : List ℕ) :
    {Γ Δ : Ctx psig} → Scope Γ → Scope Δ → Prop where
  | same {Γ : Ctx psig} {v w : Scope Γ} (active : Follows a bound v.active w.active)
      (quoted : Follows a bound v.quoted w.quoted) (root : bound = [] → v = w) :
      Aligned a bound v w

variable {v₁ : Scope Γ} {v₂ : Scope Δ}

theorem Aligned.root (v : Scope Γ) (a : Plan) : Aligned a [] v v := by
  constructor
  · constructor <;> intros <;> simp [Plan.resolve]
  · constructor <;> intros <;> simp [Plan.resolve]
  · exact fun _ => rfl

theorem Aligned.push (r : Aligned a bound v₁ v₂) (x : ℕ) :
    Aligned a (x :: bound) (v₁.push (a.binder x)) (v₂.push x) := by
  cases r with
  | same active quoted _ => exact .same (active.push x) (quoted.push x) (by simp)

theorem Aligned.under (r : Aligned a bound v₁ v₂) (xs : List ℕ) :
    Aligned a (xs ++ bound) (v₁.under (xs.map a.binder)) (v₂.under xs) := by
  induction xs with
  | nil => exact r
  | cons x xs ih => exact ih.push x

theorem Aligned.seal (r : Aligned a bound v₁ v₂) : Aligned a bound v₁.seal v₂.seal := by
  cases r with
  | same _ quoted root => exact .same quoted quoted (fun h => congrArg Scope.seal (root h))

end Mettapedia.OSLF.Binding.ProcMigration
