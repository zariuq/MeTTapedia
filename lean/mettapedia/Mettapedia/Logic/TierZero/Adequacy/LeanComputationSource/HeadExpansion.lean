module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ConstructorSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NumericImport

/-!
# Unfolding a single transparent constant

The expansion substitutes the caller's universe arguments in the
body. Closedness of that body gives a binder-preserving action.
Earlier names are fixed, including names behind projections.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Lean4Lean (VLevel)
open _root_.Lean (Name)

namespace HeadAction

open NameCoverage (Active)
open NumericImport (Installed)

def expand (c : Name) (v : Expr) : Expr → Expr
  | .const n ls => if n = c then v.instL ls else .const n ls
  | .bvar i => .bvar i
  | .sort l => .sort l
  | .lit d => .lit d
  | .app f x => .app (expand c v f) (expand c v x)
  | .lam A x => .lam (expand c v A) (expand c v x)
  | .forallE A B => .forallE (expand c v A) (expand c v B)
  | .letE A x b => .letE (expand c v A) (expand c v x) (expand c v b)
  | .proj n i x => .proj n i (expand c v x)

variable {c n : Name} {v x : Expr} {t : Theory}

theorem expanded (v : Expr) (c : Name) (ls : List VLevel) :
    expand c v (.const c ls) = v.instL ls := by simp [expand]

theorem untouched (v : Expr) (ne : n ≠ c) (ls : List VLevel) :
    expand c v (.const n ls) = .const n ls := by simp [expand,ne]

theorem expansion (c : Name) (closed : v.ClosedN 0) : Action (expand c v) where
  variableAt _ := rfl
  sort _ := rfl
  literal _ := rfl
  app _ _ := rfl
  lam _ _ := rfl
  pi _ _ := rfl
  letE _ _ _ := rfl
  project _ _ _ := rfl
  bound n ls := by
    simp only [expand]
    split
    · exact closed.instL ls
    exact trivial
  scope n ls U wf := by
    simp only [expand]
    split
    · exact Expr.LevelWF.instL wf v
    exact wf
  level n ls us := by
    simp only [expand]
    split
    · exact (Expr.instL_instL v ls us).symm
    rfl

variable (valid : t.Valid) (free : t.env.lookup c = none)
include valid free

theorem fixed_term (op : Action (expand c v)) (names : x.NamesIn (Active t)) :
    expand c v x = x := by
  apply op.unchanged (fun ⦃_⦄ h => untouched v h)
  apply ConstructorSupport.outside
  apply names.mono
  rintro _ ⟨_,hit,_⟩ member
  exact used valid free hit (List.mem_singleton.mp member)

theorem fixed_instance (op : Action (expand c v)) (names : x.NamesIn (Active t))
    (ls : List VLevel) : expand c v (x.instL ls) = x.instL ls := by
  rw [op.levels,fixed_term valid free op names]

theorem fixed_literal (v : Expr) (numbers : Installed t) (i : Nat) :
    expand c v (natLitToConstructor i) = natLitToConstructor i := by
  cases i with
  | zero => exact untouched v (used valid free numbers.zero) []
  | succ =>
    rw [natLitToConstructor,expand,untouched v (used valid free numbers.successor)]
    rfl

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
