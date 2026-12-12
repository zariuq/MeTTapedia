module

public import Mettapedia.Logic.LP.Core

/-! A fresh numeric block begins above the variables of a finite word. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.LP.FiniteNameFloor

variable {σ : LPSignature}

def maximum : List Nat → Nat
  | [] => 0
  | first :: rest => max first (maximum rest)

private theorem le_maximum {numbers : List Nat} {name : Nat} (present : name ∈ numbers) : name ≤ maximum numbers := by
  induction numbers with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact Nat.le_max_left _ _
    · exact (ih later).trans (Nat.le_max_right _ _)

/-- Read variables structurally; no deduplication or term comparison is
needed to take a maximum. -/
def aboveTerm (coordinate : σ.vars → Nat) : Term σ → Nat
  | .var name => coordinate name + 1
  | .const _ => 0
  | .app _ children => maximum (List.ofFn (fun index => aboveTerm coordinate (children index)))

theorem term_below [DecidableEq σ.vars] (coordinate : σ.vars → Nat) (term : Term σ) (name : σ.vars)
    (present : name ∈ term.freeVars) : coordinate name < aboveTerm coordinate term := by
  induction term with
  | var identity =>
    have equal : name = identity := by simpa [Term.freeVars] using present
    subst identity
    exact Nat.lt_succ_self _
  | const _ => simp [Term.freeVars] at present
  | app symbol children ih =>
    simp only [Term.freeVars, Finset.mem_biUnion, Finset.mem_univ, true_and] at present
    obtain ⟨index, atIndex⟩ := present
    exact (ih index atIndex).trans_le (le_maximum (List.mem_ofFn.mpr ⟨index, rfl⟩))

def floor (coordinate : σ.vars → Nat) (terms : List (Term σ)) : Nat :=
  max 1 (maximum (terms.map (aboveTerm coordinate)))

theorem below [DecidableEq σ.vars] {coordinate : σ.vars → Nat} {word : List (Term σ)} {term : Term σ} {name : σ.vars}
    (inWord : term ∈ word) (present : name ∈ term.freeVars) : coordinate name < floor coordinate word := by
  exact (term_below coordinate term name present).trans_le
    ((le_maximum (List.mem_map.mpr ⟨term, inWord, rfl⟩)).trans (Nat.le_max_right _ _))

end Mettapedia.Logic.LP.FiniteNameFloor
