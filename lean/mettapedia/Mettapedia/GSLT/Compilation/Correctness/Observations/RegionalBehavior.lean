module

public import Mettapedia.GSLT.Compilation.Correctness.Observations.FrameChoices

/-!
# Behavioral observations on a closed region

A map need only cover the successors of the named points. Each
successor must have a representative among them. This gives both
directions of bisimilarity on the region without a global inverse
or a condition on unreachable components.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.FamilyInterpretation.Frames

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open IndCompiler.Contextual
open Observations.LocalModal

section Relations

variable {S T : GSLT.{0}}

/-- Every step of the right-hand point can be answered at the left. -/
def Responds (S T : GSLT.{0}) (R : S.Term → T.Term → Prop) : Prop :=
  ∀ {x y}, R x y → ∀ {b}, T.Step y b → ∃ a, S.Step x a ∧ R a b

private theorem bisim_image {R : S.Term → T.Term → Prop}
    (lift : Responds S T R) (send : Responds T S (flip R))
    {x y a b} (one : R x a) (two : R y b) (same : S.Bisimilar x y) :
    T.Bisimilar a b := by
  obtain ⟨B,⟨forth,back⟩,atRoot⟩ := same
  refine ⟨fun p q => ∃ u v, R u p ∧ R v q ∧ B u v, ⟨?_,?_⟩,x,y,one,two,atRoot⟩
  · intro p q rel p' step
    obtain ⟨u,v,left,right,both⟩ := rel
    obtain ⟨u',before,arrived⟩ := lift left step
    obtain ⟨v',after,again⟩ := forth both before
    obtain ⟨q',go,met⟩ := send right after
    exact ⟨q',go,u',v',arrived,met,again⟩
  · intro p q rel q' step
    obtain ⟨u,v,left,right,both⟩ := rel
    obtain ⟨v',after,arrived⟩ := lift right step
    obtain ⟨u',before,again⟩ := back both after
    obtain ⟨p',go,met⟩ := send left before
    exact ⟨p',go,u',v',met,arrived,again⟩

private theorem from_equiv {x y z : S.Term} (e : S.Equiv x y) (go : S.Step x z) :
    S.Step y z := by
  obtain ⟨_,step,same⟩ := S.rewrites_resp_left e go
  exact S.rewrites_resp_right step (S.equations.iseqv.symm same)

/-- Only points in the closed region or their equivalent displays
are related. Different named points may have the same image. The region
can be infinite. -/
theorem region_bisimilar (f : S.Term → T.Term) (inside : S.Term → Prop)
    (equations : ∀ {x y}, S.Equiv x y → T.Equiv (f x) (f y))
    (ok : ∀ x, inside x → (∀ y, S.Step x y → ∃ z, inside z ∧ S.Equiv y z) ∧
      PreservesStepsAt S T f x ∧ CoversOutgoingAt S T f x)
    {x y} (hx : inside x) (hy : inside y) :
    T.Bisimilar (f x) (f y) ↔ S.Bisimilar x y := by
  let R : S.Term → T.Term → Prop :=
    fun a b => ∃ z, inside z ∧ S.Equiv z a ∧ T.Equiv (f z) b
  have own (u : S.Term) (here : inside u) : R u (f u) :=
    ⟨u,here,S.equations.iseqv.refl _,T.equations.iseqv.refl _⟩
  have lift : Responds S T R := by
    rintro a b ⟨z,mem,src,dst⟩ t step
    obtain ⟨closed,_,back⟩ := ok z mem
    obtain ⟨v,move,same⟩ := back t (from_equiv (T.equations.iseqv.symm dst) step)
    obtain ⟨w,here,eq⟩ := closed v move
    exact ⟨v,from_equiv src move,w,here,S.equations.iseqv.symm eq,
      T.equations.iseqv.trans (equations (S.equations.iseqv.symm eq)) same⟩
  have send : Responds T S (flip R) := by
    rintro b a ⟨z,mem,src,dst⟩ u step
    obtain ⟨closed,forth,_⟩ := ok z mem
    have move := from_equiv (S.equations.iseqv.symm src) step
    obtain ⟨w,here,eq⟩ := closed u move
    exact ⟨f u,from_equiv dst (forth u move),w,here,S.equations.iseqv.symm eq,
      equations (S.equations.iseqv.symm eq)⟩
  exact ⟨bisim_image send lift (own x hx) (own y hy),bisim_image lift send (own x hx) (own y hy)⟩

end Relations

variable {P A : Program} {s : Scope} {f : FamilyReading.Receiving.ActionOf A P}
  {xs : List A.State} {Obj : Type*} {Tm : Obj → Type} {Hom : Obj → Obj → Type} {G : Type}

/-- If both questions start inside the region, the two runs of
Transform induce the same verdict on bisimilarity. -/
theorem Region.behavior (h : Region (P := P) (A := A) source s f.state xs)
    (path : Positive.Route f) (displays : FamilyReading.Receiving.DisplayAction f)
    (plain : DependentJudgments.Motion.Display.plainTerms A.root)
    (X : Interface.Frames Tm Hom) (z : Obj) (prior : G)
    {x y} (hx : x ∈ xs) (hy : y ∈ xs) :
    (Observation.behavior (P := P) s (f.state x) (f.state y)).holds (live X z prior) ↔
      (Observation.behavior (P := A) s x y).holds (live X z prior) := by
  rw [live_eq]
  exact region_bisimilar (S := shown source s A) (T := shown source s P)
    f.state (· ∈ xs) (Observations.ConservativeGrowth.displayGraph_mapEquiv path.preserves displays plain)
    h hx hy

#print axioms region_bisimilar
#print axioms Region.behavior

end Mettapedia.GSLT.FamilyInterpretation.Frames
