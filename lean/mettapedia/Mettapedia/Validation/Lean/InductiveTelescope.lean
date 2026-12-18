module

prelude
public import Init.Prelude
public meta import Lean.Elab.Command

/-!
# Inductive telescopes and their generated recursors

Each theorem is a separate export root. Its proof evaluates a generated rule
on a constructor, so the exported block contains both the original domains
and the binder types chosen by the kernel for the recursor.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Validation.Lean.InductiveTelescope

/-- The optional field remains annotated on the constructor. -/
inductive Label where
  | mk (bit : optParam Bool false)

theorem readLabel :
    Eq (@Label.rec (fun _ => Bool) (fun b => b) (.mk true)) true :=
  Eq.refl true

@[expose] def result (_ : Bool) : Type 1 := Type

-- The inductive elaborator expects a syntactic sort. Submit
-- Family (b : Bool) : result b to the kernel with the application intact.
open _root_.Lean in
run_cmd do
  let family := `Mettapedia.Validation.Lean.InductiveTelescope.Family
  let bool := mkConst ``Bool
  let ty := mkForall `b .default bool (mkApp (mkConst ``result) (mkBVar 0))
  let ctor := mkForall `b .implicit bool
    (mkForall `bit .default bool (mkApp (mkConst family) (mkBVar 1)))
  Elab.Command.liftCoreM <| addDecl (.inductDecl [] 1 [⟨family, ty, [⟨family ++ `mk, ctor⟩]⟩] false)

theorem readFamily (b : Bool) :
    Eq (@Family.rec b (fun _ => Bool) (fun v => v) (.mk true)) true :=
  Eq.refl true

/-- A parameter and an index each carry an output annotation. -/
inductive Selected (α : outParam Type) : semiOutParam Bool → Type where
  | mk (x : α) : Selected α true

theorem readSelected :
    Eq (@Selected.rec Bool (fun _ _ => Bool) (fun v => v) true (.mk true)) true :=
  Eq.refl true

/-- The recursive hypothesis abstracts over the argument of the child function. -/
inductive Branch where
  | leaf
  | branch (kids : ∀ (_ : optParam Bool false), Branch)

theorem readBranch :
    Eq (@Branch.rec (fun _ => Bool) true (fun _ ih => ih true)
      (.branch (fun _ => .leaf))) true :=
  Eq.refl true

-- A private helper may occur in the mutual-group metadata without being
-- a dependency of the exported value.
open _root_.Lean in
run_cmd do
  let name := `Mettapedia.Validation.Lean.InductiveTelescope.signal
  Elab.Command.liftCoreM <| addDecl (.opaqueDecl {
    name, levelParams := [], type := mkConst ``Bool, value := mkConst ``Bool.true,
    isUnsafe := false, all := [name ++ `loop, name] })

end Mettapedia.Validation.Lean.InductiveTelescope
