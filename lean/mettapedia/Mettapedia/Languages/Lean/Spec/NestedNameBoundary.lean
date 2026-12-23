module
import all Init.Meta.Defs
import all Init.Data.Repr

public import Mettapedia.Languages.Lean.Spec.NestedCollision
public import Mettapedia.Languages.Lean.Spec.NestedExpansionFuel

/-!
# The boundary at 256 attempts

With 256 suffixes occupied, one more attempt discovers the only
copy and the typed row computation yields the auxiliary mutual
declaration shown here. NestedNameAdmission also checks this declaration and
establishes recovery at the larger bound.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested.NameControl

def loaded (n : Nat) : Loaded :=
  ⟨⟨key,[]⟩,⟨candidate `Empty (n+1),type0,[],.succ .zero,[]⟩⟩

def auxiliary (n : Nat) : InductDecl :=
  let copy := candidate `Empty (n+1)
  let new := Expr.const copy []
  let field : Field := ⟨new,new,.succ .zero,.recursive [] 1 []⟩
  ⟨0,[],[⟨`Tree,type0,[],.succ .zero,[
    ⟨`Tree.node,[],[field],[]⟩],none⟩,⟨copy,type0,[],.succ .zero,[],none⟩]⟩

def result (n : Nat) : Expansion := ⟨auxiliary n,[⟨key,[]⟩]⟩

theorem read (n : Nat) : load (base n) tree (requested n) = .ok (loaded n) := by
  rw [requested,loaded,label]
  with_unfolding_all rfl

theorem complete :
    Realized (base 256) 257 tree true .safe [] .strictNeverZero (result 256) := by
  refine ⟨source_shape,[requested 256],[loaded 256],(auxiliary 256).types,
    gather_exact.mp (gather_enough 256),.cons (read 256) .nil,?_,rfl⟩
  refine .cons ?_ (.cons ?_ .nil)
  · with_unfolding_all rfl
  · with_unfolding_all rfl

theorem difference :
    expand (base 256) 256 tree true .safe [] .strictNeverZero = .error .exhausted ∧
    expand (base 256) 257 tree true .safe [] .strictNeverZero = .ok (result 256) ∧
    (result 256).copies.length = 1 :=
  ⟨expand_blocked _ _,expand_exact.mpr complete,rfl⟩

theorem persists {fuel : Nat} (more : 257 ≤ fuel) :
    expand (base 256) fuel tree true .safe [] .strictNeverZero = .ok (result 256) :=
  expand_mono more difference.2.1

end Mettapedia.Languages.Lean.Spec.Nested.NameControl
