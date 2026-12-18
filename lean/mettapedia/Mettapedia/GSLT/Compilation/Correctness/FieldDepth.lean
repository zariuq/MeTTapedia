module

public import Mettapedia.GSLT.Compilation.Correctness.FieldRefutation
public import Mettapedia.GSLT.Compilation.Correctness.DependentData

/-!
# A finite check for rigid conflicts

Looking inside a constructor always moves to a proper subterm of its
value. Its type can grow under substitution. Only the depth of the
value bounds this traversal. This decides the existence of a rigid
field conflict, independently of the search for typing derivations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

open DependentFormation (depth arguments assignment)
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

variable {n : Nat} {H : Type}

private theorem positive (x : Tm H n) : 0 < depth x := by
  cases x <;> rw [depth] <;> omega

private theorem argument {f : Tm H n} {acc xs c} (ok : arguments f acc = some (c,xs))
    (x : Tm H n) (mem : x ∈ xs) : x ∈ acc ∨ depth x < depth f := by
  induction f with
  | const =>
    cases ok
    exact .inl mem
  | app f a ih _ =>
    rw [depth]
    rcases ih (acc := a :: acc) ok x mem with here | small
    · rcases List.mem_cons.mp here with rfl | old
      · exact .inr (by omega)
      · exact .inl old
    · exact .inr (by omega)
  | _ => cases ok

def Check.height : Check → Nat
  | .scope _ => 0
  | .field _ x _ => depth x

variable (e : Entry)

theorem descends {q child : Check} (mem : child ∈ fields e q) :
    child.height < q.height := by
  cases q with
  | scope => contradiction
  | field Γ x a =>
    rw [fields] at mem
    split at mem
    · contradiction
    · rename_i c xs args
      split at mem
      · contradiction
      · split at mem
        · rename_i len
          dsimp only at mem
          split at mem
          · rcases List.mem_cons.mp mem with rfl|sub
            · exact positive x
            · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp sub
              apply Or.resolve_left (argument args _ (List.get_mem xs _))
              simp
          · contradiction
        · contradiction

theorem Conflict.bounded {q : Check} {path : List Nat} (bad : Conflict e q path) :
    path.length ≤ q.height := by
  induction bad with
  | here => exact Nat.zero_le _
  | inside read _ ih =>
    exact Nat.succ_le_of_lt (ih.trans_lt (descends e (List.mem_of_getElem? read)))

def obstruction (q : Check) := conflict e q.height q

theorem obstruction_iff (q : Check) : (obstruction e q).isSome ↔ ∃ path, Conflict e q path := by
  rw [obstruction,conflict_iff]
  exact ⟨fun ⟨path,h,_⟩ => ⟨path,h⟩,fun ⟨path,h⟩ => ⟨path,h,h.bounded e⟩⟩

#print axioms descends
#print axioms obstruction_iff

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments
