module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingPaths
public import Mettapedia.Languages.Lean.Spec.ProjectionWalk
public import Mettapedia.Languages.Lean.Spec.ProjectionFree
import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProjectionLibrary

/-!
# The constructor telescope behind a projection

The earlier field test remembers the receiver's sort. A context
action maps a domain at the outer depth and its codomain one binder
further in. The test only has to be transported for variables still
used by the codomain.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Derives)
open Lean4Lean (VLevel)
open _root_.Lean (Name DefinitionSafety)
open ProjectionWalk (Through earlier)

namespace TypeGeneration

variable {t : Theory} {U n i k : Nat} {s : DefinitionSafety} {Γ : List LocalDecl} {owner : Name}
    {S A x : Expr} {l : VLevel}

def Tested (t : Theory) (U : Nat) (s : DefinitionSafety) (Γ : List LocalDecl)
    (l : VLevel) (A : Expr) :=
  ¬ projStructNeverProp t.guard l → Derives t U s Γ A A (.sort .zero)

theorem field_steps {ps ts ds bs : List Expr} {body : Expr}
    (width : ps.length = n)
    (start : ts[0]? = some S)
    (steps : ∀ j : Fin (n+i), ts[j.val]? =
      some (.forallE (ds.getD j.val (.sort .zero)) (bs.getD j.val (.sort .zero))))
    (next : ∀ j : Fin (n+i), ts[j.val+1]? =
      some ((bs.getD j.val (.sort .zero)).inst
        ((ps ++ (List.range i).map (fun j => Expr.proj owner j x)).getD j.val (.sort .zero))))
    (depends : ∀ j : Fin (n+i), n ≤ j.val → ¬ projStructNeverProp t.guard l →
      (bs.getD j.val (.sort .zero)).hasLooseBVar 0 = true →
      Derives t U s Γ (ds.getD j.val (.sort .zero)) (ds.getD j.val (.sort .zero)) (.sort .zero))
    (last : ts[n+i]? = some (.forallE A body)) :
    Through (earlier n (Tested t U s Γ l)) 0 S
      (ps ++ (List.range i).map (fun j => Expr.proj owner j x)) (.forallE A body) := by
  refine ProjectionLibrary.through start ?_ ?_
  · simpa only [List.length_append,List.length_map,List.length_range,width] using last
  · intro j hit
    rw [List.length_append,List.length_map,List.length_range,width] at hit
    let pos : Fin (n+i) := ⟨j,hit⟩
    rw [Nat.zero_add]
    exact ⟨_,_,steps pos,next pos,fun before used guard => depends pos before guard used⟩

theorem map_fields {ps : List Expr} {test other : Expr → Prop}
    (f g : Expr → Expr)
    (pi : ∀ a b, f (.forallE a b) = .forallE (f a) (g b))
    (put : ∀ b a, f (b.inst a) = (g b).inst (f a))
    (used : ∀ b, (g b).hasLooseBVar 0 = b.hasLooseBVar 0)
    (change : ∀ a, test a → other (f a))
    (walk : Through (earlier n test) k S ps A) :
    Through (earlier n other) k (f S) (ps.map f) (f A) := by
  induction walk with
  | stop => exact .stop
  | enter prior _ ih =>
    rw [pi,List.map_cons]
    rw [put] at ih
    refine .enter ?_ ih
    intro before dependent
    rw [used] at dependent
    exact change _ (prior before dependent)

end TypeGeneration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
