module

public import Mettapedia.Machines.BindingTreeImages
public import Mettapedia.Machines.DelayedBindingTreeControls

/-!
# Open operands, multiple binders and a comparison cutoff
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Images.Controls

open Mettapedia.Machines.ImageAgreement
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open BindingTrees.Controls

deriving instance DecidableEq for Op

def against (limit : Nat) (x y : T) (xs ys : Array T) :=
  machine.agrees limit (Binders.start x xs) (Binders.start y ys)

def left : T := .node .left .nil
def right : T := .node .right .nil

theorem ordered :
    against 4 (pair (.idx 1) (.idx 0)) (pair left right) #[left,right] #[] = true ∧
    against 4 (pair (.idx 0) (.idx 1)) (pair left right) #[left,right] #[] = false := by
  decide +kernel

theorem binding :
    against 5 (bind (.idx 0) (.idx 1)) (bind (.idx 2) (.idx 3)) #[.idx 2] #[] = true ∧
    against 5 (bind (.idx 0) (.idx 1)) (bind (.idx 2) (.idx 2)) #[.idx 2] #[] = false := by
  decide +kernel

def multiBinder (n : Nat) (x : T) : T := .node .lam (.cons n x .nil)

theorem multiple :
    against 4 (multiBinder 3 (.idx 3)) (multiBinder 3 (.idx 6)) #[.idx 3] #[] = true ∧
    against 4 (multiBinder 3 (.idx 3)) (multiBinder 2 (.idx 6)) #[.idx 3] #[] = false ∧
    against 4 (multiBinder 3 (.idx 6)) (multiBinder 3 (.idx 4)) #[left,right] #[] = true := by
  decide +kernel

theorem retained :
    against 1 keep keep #[loop] #[value] = true ∧
    against 1 (pair (.idx 0) (.idx 0)) (pair left left) #[left] #[] = false ∧
    against 3 (pair (.idx 0) (.idx 0)) (pair left left) #[left] #[] = true := by
  decide +kernel

end Mettapedia.Machines.Delayed.BindingTrees.Images.Controls
