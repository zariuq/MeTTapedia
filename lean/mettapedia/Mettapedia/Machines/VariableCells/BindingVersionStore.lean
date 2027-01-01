module

public import Mettapedia.Machines.VariableCells.WrittenOut
public import Mettapedia.Languages.MeTTa.BindingVersions

/-!
# The versions of MeTTa bindings serve as the shared store

`Languages.MeTTa.BindingVersions` has versions of bindings that share their past: a version is another
one with a binding added. Together with a note of which variables are there, so that a variable can be
there and free, they are a store of versions as the cells need it (`bindingVersions`). So all theorems on
branches hold with them (`bindings_read_their_own`). A variable can also be taken out of them
(`droppingBindingVersions`), so they serve for cells that are written out when somebody looks, too
(`written_out_bindings_read_their_own`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Var vars)
open Mettapedia.Languages.MeTTa.BindingVersions (Version logicalWrite)

/-- Versions of MeTTa bindings, with the variables that are there. A binding extends the version. A
variable that comes in free changes nothing, unless the version still has a binding for an older
variable of the same name: then a new root is made without it. -/
def bindingVersions : Versions Var Atom (Version × List Var) where
  start := (.root fun _ => none, [])
  find v x := if x ∈ v.2 then some (v.1.denote x) else none
  add v x
    | some t => (.extend v.1 ⟨x, t⟩, x :: v.2)
    | none => (if (v.1.denote x).isNone then v.1 else .root (Function.update v.1.denote x none), x :: v.2)
  find_start _ := rfl
  find_add v x c := by
    funext y
    by_cases same : y = x
    · subst same
      cases c with
      | some t => simp [logicalWrite]
      | none =>
        by_cases free : (v.1.denote y).isNone
        · simpa [free] using Option.isNone_iff_eq_none.1 free
        · simp [free]
    · cases c with
      | some t => simp [logicalWrite, same]
      | none =>
        by_cases free : (v.1.denote x).isNone <;> simp [free, same]

/-- **Every branch reads its own bindings**, with cells for its variables and with versions of MeTTa
bindings for what goes out. -/
theorem bindings_read_their_own (ops : List (ℕ × Op Var Atom)) (i : ℕ) (x : Var) :
    ask (Branch.look bindingVersions) (run (Branch.step bindingVersions vars) (begin bindingVersions) ops)
        i x =
      ask Separate.look (run (Separate.step vars) [{}] ops) i x :=
  every_branch_reads_its_own bindingVersions vars ops i x

/-- The same versions. Taking a variable out makes it free and strikes it from the note of what is there. -/
def droppingBindingVersions : DroppingVersions Var Atom (Version × List Var) :=
  { bindingVersions with
    drop := fun v x => ((bindingVersions.add v x none).1, v.2.filter fun y => decide (y ≠ x))
    find_drop := fun v x => by
      funext y
      have added := congrFun (bindingVersions.find_add v x none) y
      by_cases same : y = x
      · subst same
        simp [bindingVersions]
      · rw [Function.update_of_ne same] at added ⊢
        rw [← added]
        simp [bindingVersions, same] }

/-- **Every branch reads its own bindings**, if they stay in cells and are written out as versions of MeTTa bindings
only when somebody looks. -/
theorem written_out_bindings_read_their_own (ops : List (ℕ × Op Var Atom)) (i : ℕ) (x : Var) :
    ask (OnCells.look droppingBindingVersions)
        (run (OnCells.step droppingBindingVersions vars) (OnCells.begin droppingBindingVersions) ops) i x =
      ask Separate.look (run (Separate.step vars) [{}] ops) i x :=
  everybody_reads_his_own droppingBindingVersions vars ops i x

end Mettapedia.Machines.VariableCells
