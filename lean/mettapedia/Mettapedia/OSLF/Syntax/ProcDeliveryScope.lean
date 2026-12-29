module

public import Mettapedia.OSLF.Syntax.ProcInputs
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.SubstitutionShadowing

/-!
# Transporting a substitution under a simultaneous input

The valuation of an occurrence depends on how its value is used.
New variables shadow old entries in both readings. Only the active
reading receives a substitution. All old images move by weakening
when the declaration list is disjoint from their free variables.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ProcMigration

open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.Basic.Hygiene


variable {Γ : Ctx psig}

/-- Substitution at a free occurrence first determines the term to
read. In particular a datum need not define a name. -/
def Valuation.after (v : Valuation Γ) (s : Subst) : Valuation Γ where
  data x := v.value (substData s (.var x))
  channel x := v.name (substName s (.var x))

def Scope.after (v : Scope Γ) (s : Subst) : Scope Γ := ⟨v.active.after s,v.quoted⟩

theorem Valuation.after_name (v : Valuation Γ) (s : Subst) (n : Name) :
    v.name (substName s n) = (v.after s).name n := by cases n <;> rfl

mutual
theorem Valuation.after_value (v : Valuation Γ) (s : Subst) : ∀ d : Data,
    v.value (substData s d) = (v.after s).value d
  | .var _ => rfl
  | .atom _ => by rw [substData,value,value]
  | .name n => by rw [substData,value,value,after_name]
  | .tuple ds => by rw [substData,value,value,after_values]
termination_by structural d => d

theorem Valuation.after_values (v : Valuation Γ) (s : Subst) : ∀ ds : List Data,
    v.values (ds.map (substData s)) = (v.after s).values ds
  | [] => rfl
  | d :: ds => by rw [List.map_cons,values,values,after_value,after_values]
termination_by structural ds => ds
end

theorem Valuation.after_channels (v : Valuation Γ) (s : Subst) (cs : List JoinClause) :
    v.channels (substJoinClauses s cs) = (v.after s).channels cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rw [substJoinClauses,channels,channels,ih,substJoinClause]
    dsimp only
    rw [after_name]

theorem tuple_weaken (ds : List (D Γ)) :
    weaken (t := PSrt.dat) (tuple ds) = tuple (ds.map weaken) := by
  let σ : Sub psig Γ (PSrt.dat :: Γ) := fun _ i => .var (.succ i)
  have changeVars : (bind σ : D Γ → D (PSrt.dat :: Γ)) = weaken :=
    funext (fun t => bind_var_eq_rename (fun _ i => .succ i) t)
  rw [← changeVars,tuple_bind]

theorem Valuation.push_name (v : Valuation Γ) (x : ℕ) (n : Name) (h : x ∉ nameVars n) :
    (v.push x).name n = (v.name n).map weaken := by
  cases n with
  | var y =>
    have ne : x ≠ y := by simpa [nameVars] using h
    simp [name,push,ne]
  | _ => rfl

mutual
theorem Valuation.push_value (v : Valuation Γ) (x : ℕ) : ∀ d : Data, x ∉ dataVars d →
    (v.push x).value d = (v.value d).map weaken
  | .atom _,_ => rfl
  | .var y,h => by
    have ne : x ≠ y := by simpa [dataVars] using h
    simp [value,push,ne]
  | .name n,h => by
    rw [dataVars] at h
    rw [value,value,push_name _ _ _ h]
    cases v.name n <;> rfl
  | .tuple ds,h => by
    rw [dataVars] at h
    rw [value,value,push_values _ _ _ h]
    cases v.values ds with
    | none => rfl
    | some vs => exact congrArg some (tuple_weaken vs).symm
termination_by structural d _ => d

theorem Valuation.push_values (v : Valuation Γ) (x : ℕ) : ∀ ds : List Data,
    x ∉ ds.flatMap dataVars → (v.push x).values ds = (v.values ds).map (List.map weaken)
  | [],_ => rfl
  | d :: ds,h => by
    simp only [List.flatMap_cons,List.mem_append,not_or] at h
    rw [values,values,push_value _ _ _ h.1,push_values _ _ _ h.2]
    cases v.value d <;> cases v.values ds <;> rfl
termination_by structural ds _ => ds
end

theorem image_apart {s : Subst} {x y : ℕ} {d : Data} (h : x ∉ rangeVars s)
    (entry : lookup y s = some d) : x ∉ dataVars d :=
  fun hx => h (List.mem_flatMap.mpr ⟨(y,d),lookup_support entry,hx⟩)

theorem Valuation.push_after (v : Valuation Γ) (s : Subst) (x : ℕ) (h : x ∉ rangeVars s) :
    (v.push x).after (eraseVar x s) = (v.after s).push x := by
  apply Valuation.ext <;> intro i
  · by_cases eq : x = i
    · subst i; simp [after,substData,lookup_erase,value,push]
    · simp only [after,push,substData,lookup_erase,ite_eq_right eq]
      cases entry : lookup i s with
      | none => simp [value,eq]
      | some d => exact v.push_value x d (image_apart h entry)
  · by_cases eq : x = i
    · subst i; simp [after,substName,lookup_erase,name,push]
    · simp only [after,push,substName,lookup_erase,ite_eq_right eq]
      cases entry : lookup i s with
      | none => simp [name,eq]
      | some d =>
        cases d with
        | name n =>
          have fresh := image_apart h entry
          rw [dataVars] at fresh
          exact v.push_name x n fresh
        | _ => simp [name,eq]

theorem Scope.push_after (v : Scope Γ) (s : Subst) (x : ℕ) (h : x ∉ rangeVars s) :
    (v.push x).after (eraseVar x s) = (v.after s).push x :=
  congrArg (fun u => Scope.mk u (v.quoted.push x)) (v.active.push_after s x h)

theorem Scope.under_after (v : Scope Γ) (s : Subst) (xs : List ℕ) (h : Apart s xs) :
    (v.under xs).after (eraseVars xs s) = (v.after s).under xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨single,tail⟩ := apart_cons.mp h
    change ((v.under xs).push x).after (eraseVars xs (eraseVar x s)) =
      ((v.after s).under xs).push x
    rw [erase_later,push_after _ _ _ (fun hx => single (range_block xs s hx)),ih tail]

end Mettapedia.OSLF.Binding.ProcMigration
