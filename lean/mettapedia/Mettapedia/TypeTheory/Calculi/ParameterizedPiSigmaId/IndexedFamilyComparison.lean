module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilyPolynomial
public import Mettapedia.TypeTheory.IndexedPolynomialRecoding

/-!
# Comparing field descriptions of the same constructor inventory

Keep the tag. Translate the ordinary payload, translate the output
index and match positions with their own child indices. These local
checks suffice for a constructor-preserving equivalence of trees.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field.Family

open Mettapedia.TypeTheory

universe u v w z a

variable {B : Type u} {C : Type v} {I : B → Type w} {J : C → Type z}
   {Tag : Type a} {p q : Tag → Shape}

abbrev Places (f : Family I Tag p) (b : B) (t : Tag) (x : f.Data b t) :=
  (layout (f.fields b t) x).Pos

structure Comparison (f : Family I Tag p) (g : Family J Tag q) where
  context : B → C
  index : ∀ b, I b ≃ J (context b)
  data : ∀ b t, f.Data b t ≃ g.Data (context b) t
  result : ∀ b t x, g.result (context b) t (data b t x) = index b (f.result b t x)
  positions : ∀ b t x, f.Places b t x ≃ g.Places (context b) t (data b t x)
  child : ∀ b t x j, index b (next (f.fields b t) x j) =
    next (g.fields (context b) t) (data b t x) (positions b t x j)

namespace Comparison

variable {f : Family I Tag p} {g : Family J Tag q} (r : Comparison f g)

def node (b : B) (i : I b) : f.Node b i ≃ g.Node (r.context b) (r.index b i) where
  toFun x := ⟨x.tag,r.data b _ x.data,(r.result ..).trans (congrArg (r.index b) x.target)⟩
  invFun y :=
    ⟨y.tag,(r.data b _).symm y.data,by
      apply (r.index b).injective
      rw [← r.result,Equiv.apply_symm_apply,y.target]⟩
  left_inv x := by simp
  right_inv y := by simp

def recoding : IndexedPolynomial.Recoding f.polynomial g.polynomial where
  context := r.context
  index b := r.index b
  shapes := r.node
  positions := fun {b _} x => r.positions b x.tag x.data
  next := fun {b _} x j => r.child b x.tag x.data j

noncomputable def trees (b : B) (i : I b) :
    f.polynomial.Fix b i ≃ g.polynomial.Fix (r.context b) (r.index b i) :=
  r.recoding.equivalence _ _

theorem construct {b : B} {i : I b} (s : f.Node b i) (a : f.Parts s) :
    ∃ ys : ∀ j, g.polynomial.Fix (r.context b) (g.polynomial.next (r.node b i s) j),
      r.trees b i (f.construct s a) = .roll (r.node b i s) ys ∧
        ∀ j, ys (r.positions b s.tag s.data j) =
          cast (congrArg (g.polynomial.Fix (r.context b)) (r.child b s.tag s.data j))
            (r.trees b _ (f.order s a j)) :=
  r.recoding.preserves_address s (f.order s a)

end Comparison
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.Paths.Field.Family
